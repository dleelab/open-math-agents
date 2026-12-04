import OMAStatements.S_mo_179780

open scoped OnePoint Topology
open Filter Set

private lemma dense_sigma_stoneCech (slice : ℕ → Type) [∀ n, TopologicalSpace (slice n)] :
    Dense (Set.range (fun p : Σ n, slice n => (⟨p.1, stoneCechUnit p.2⟩ : Σ n, StoneCech (slice n)))) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨⟨n, y⟩, hy⟩ := hne
  have hUn : IsOpen ((fun y : StoneCech (slice n) => (⟨n, y⟩ : Σ m, StoneCech (slice m))) ⁻¹' U) :=
    hU.preimage continuous_sigmaMk
  have hne_n : ((fun y : StoneCech (slice n) => (⟨n, y⟩ : Σ m, StoneCech (slice m))) ⁻¹' U).Nonempty :=
    ⟨y, hy⟩
  obtain ⟨z, hzU, ⟨x, rfl⟩⟩ := (dense_iff_inter_open.mp denseRange_stoneCechUnit) _ hUn hne_n
  exact ⟨⟨n, stoneCechUnit x⟩, hzU, ⟨⟨n, x⟩, rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_179780.main := by
  intro slice _ _ f
  constructor
  · rintro ⟨⟨C, hC0, hC⟩, hvan⟩
    have hcb : IsCompact (Metric.closedBall (0 : ℂ) C) := isCompact_closedBall 0 C
    haveI : CompactSpace (Metric.closedBall (0 : ℂ) C) := isCompact_iff_compactSpace.mp hcb
    let fn : ∀ n, slice n → Metric.closedBall (0 : ℂ) C := fun n x =>
      ⟨f ⟨n, x⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨n, x⟩⟩
    let gn : ∀ n, StoneCech (slice n) → ℂ := fun n y =>
      (stoneCechExtend (α := slice n) (β := Metric.closedBall (0 : ℂ) C)
        (continuous_of_discreteTopology (f := fn n)) y : ℂ)
    have hgn_cont : ∀ n, Continuous (gn n) := fun n =>
      continuous_subtype_val.comp (continuous_stoneCechExtend _)
    have hgn_unit : ∀ n (x : slice n), gn n (stoneCechUnit x) = f ⟨n, x⟩ := by
      intro n x
      dsimp [gn]
      have h := congrFun (stoneCechExtend_extends (continuous_of_discreteTopology (f := fn n))) x
      exact congrArg Subtype.val h
    let g : (Σ n, StoneCech (slice n)) → ℂ := fun p => gn p.1 p.2
    have hg_cont : Continuous g := continuous_sigma hgn_cont
    have hg_van : Tendsto g (cocompact (Σ n, StoneCech (slice n))) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := hvan (ε / 2) (half_pos hε)
      have hK_comp : IsCompact {p : Σ n, StoneCech (slice n) | p.1 < N} := by
        have heq : {p : Σ n, StoneCech (slice n) | p.1 < N} =
            ⋃ n ∈ Finset.range N, (Sigma.mk n '' (Set.univ : Set (StoneCech (slice n)))) := by
          ext ⟨m, y⟩
          simp
        rw [heq]
        exact (Finset.finite_toSet (Finset.range N)).isCompact_biUnion fun n _ =>
          isCompact_univ.image continuous_sigmaMk
      rw [Filter.eventually_iff]
      refine Filter.mem_of_superset (mem_cocompact.mpr ⟨_, hK_comp, Subset.rfl⟩) ?_
      rintro ⟨n, y⟩ hnot
      simp only [mem_compl_iff, mem_setOf_eq, not_lt] at hnot
      have hle : ‖gn n y‖ ≤ ε / 2 := by
        have hcl : IsClosed {z : StoneCech (slice n) | ‖gn n z‖ ≤ ε / 2} :=
          isClosed_le (continuous_norm.comp (hgn_cont n)) continuous_const
        have hsub : Set.range (stoneCechUnit (α := slice n)) ⊆
            {z : StoneCech (slice n) | ‖gn n z‖ ≤ ε / 2} := by
          rintro _ ⟨x, rfl⟩
          simp only [mem_setOf_eq, hgn_unit]
          exact le_of_lt (hN n hnot x)
        have hclosure := closure_minimal hsub hcl
        rw [denseRange_stoneCechUnit.closure_eq] at hclosure
        exact hclosure (mem_univ y)
      change dist (gn n y) 0 < ε
      rw [dist_zero_right]
      linarith
    let Ffun : OnePoint (Σ n, StoneCech (slice n)) → ℂ := fun z =>
      match z with
      | ∞ => 0
      | (p : Σ n, StoneCech (slice n)) => g p
    have hF_cont : Continuous Ffun :=
      (OnePoint.continuous_iff Ffun).mpr ⟨by rwa [coclosedCompact_eq_cocompact], hg_cont⟩
    refine ⟨⟨Ffun, hF_cont⟩, ⟨rfl, hgn_unit⟩, ?_⟩
    rintro G ⟨hGinf, hGunit⟩
    ext z
    cases z with
    | infty => exact hGinf
    | coe p =>
      have hEq : (fun q : Σ n, StoneCech (slice n) => G ↑q) = g := by
        apply Continuous.ext_on (dense_sigma_stoneCech slice)
          (G.continuous.comp OnePoint.continuous_coe) hg_cont
        rintro _ ⟨⟨n, x⟩, rfl⟩
        simpa [g, hgn_unit] using hGunit n x
      exact congrFun hEq p
  · rintro ⟨F, ⟨hFinf, hFunit⟩, _⟩
    constructor
    · obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
      rw [← hFunit x.1 x.2]
      exact le_trans (hC _ (mem_univ _)) (le_max_left _ _)
    · intro ε hε
      have htend : Tendsto (fun p : Σ n, StoneCech (slice n) => F ↑p) (cocompact _) (𝓝 (F ∞)) := by
        have h := ((OnePoint.continuous_iff F).mp F.continuous).1
        rwa [coclosedCompact_eq_cocompact] at h
      rw [hFinf] at htend
      have hmem_co : (fun p : Σ n, StoneCech (slice n) => F ↑p) ⁻¹' Metric.ball 0 ε ∈ cocompact _ :=
        htend (Metric.ball_mem_nhds 0 hε)
      obtain ⟨K, hKcomp, hKsub⟩ := mem_cocompact.mp hmem_co
      have hopen : ∀ n : ℕ, IsOpen {p : Σ m, StoneCech (slice m) | p.1 = n} := by
        intro n
        rw [isOpen_sigma_iff]
        intro m
        by_cases hm : m = n
        · subst hm; convert isOpen_univ; ext y; simp
        · convert isOpen_empty; ext y; simp [hm]
      obtain ⟨s, hs⟩ := hKcomp.elim_finite_subcover
        (fun n : ℕ => {p : Σ m, StoneCech (slice m) | p.1 = n})
        hopen
        (fun ⟨n, y⟩ _ => Set.mem_iUnion.mpr ⟨n, rfl⟩)
      let N := (s.sup id) + 1
      refine ⟨N, fun n hn x => ?_⟩
      have hnotK : (⟨n, stoneCechUnit x⟩ : Σ m, StoneCech (slice m)) ∉ K := by
        intro hmem
        have hmem_u := hs hmem
        simp only [mem_iUnion] at hmem_u
        obtain ⟨m, hm, hmn⟩ := hmem_u
        have hmn' : n = m := hmn
        have hle : m ≤ s.sup id := Finset.le_sup (f := id) hm
        omega
      have hball : F ↑(⟨n, stoneCechUnit x⟩ : Σ m, StoneCech (slice m)) ∈ Metric.ball 0 ε :=
        hKsub hnotK
      rw [hFunit n x, Metric.mem_ball, dist_zero_right] at hball
      exact hball
