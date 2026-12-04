import OMAStatements.S_mo_127878

private def redWords (k : ℕ) : ℕ → Finset (List (Fin k × Bool))
  | 0 => {[]}
  | 1 => Finset.univ.image (fun a : Fin k × Bool => [a])
  | n + 2 =>
    (redWords k (n + 1)).biUnion fun w =>
      match w with
      | [] => ∅
      | b :: _ =>
        (Finset.univ.filter (fun a : Fin k × Bool => a ≠ (b.1, !b.2))).image (fun a => a :: w)

private lemma mem_redWords_iff (k : ℕ) : ∀ n (w : List (Fin k × Bool)),
    w ∈ redWords k n ↔ FreeGroup.IsReduced w ∧ w.length = n := by
  intro n
  induction n with
  | zero =>
    intro w
    simp only [redWords, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨by simp [FreeGroup.IsReduced], rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  | succ n ih =>
    cases n with
    | zero =>
      intro w
      simp only [redWords, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨by simp [FreeGroup.IsReduced], rfl⟩
      · rintro ⟨_, hlen⟩
        rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
        · simp at hlen
        · exact ⟨a, rfl⟩
        · simp at hlen
    | succ n =>
      intro w
      simp only [redWords, Finset.mem_biUnion]
      constructor
      · rintro ⟨u, hu, hmem⟩
        obtain ⟨hred_u, hlen_u⟩ := (ih u).mp hu
        rcases u with _ | ⟨b, t⟩
        · simp at hlen_u
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          obtain ⟨a, hne, rfl⟩ := hmem
          refine ⟨?_, by simp [hlen_u]⟩
          rw [FreeGroup.isReduced_cons_cons]
          refine ⟨?_, hred_u⟩
          intro h1
          by_contra h2
          apply hne
          exact Prod.ext h1 (by cases ha : a.2 <;> cases hb : b.2 <;> simp_all)
      · rintro ⟨hred, hlen⟩
        rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
        · simp at hlen
        · simp at hlen
        · rw [FreeGroup.isReduced_cons_cons] at hred
          refine ⟨b :: t, (ih (b :: t)).mpr ⟨hred.2, by simpa using hlen⟩, ?_⟩
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨a, ?_, rfl⟩
          intro heq
          have h1 : a.1 = b.1 := by rw [heq]
          have h2 : a.2 = !b.2 := by rw [heq]
          have h3 := hred.1 h1
          cases hb : b.2 <;> simp_all

private lemma card_redWords (k n : ℕ) (hn : 1 ≤ n) :
    (redWords k n).card = 2 * k * (2 * k - 1) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one, redWords]
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    simp [Fintype.card_prod, mul_comm]
  | succ m ih =>
    have hstep : m + 1 + 1 = m + 2 := rfl
    rw [show m + 1 + 1 - 1 = m + 1 by omega]
    simp only [redWords]
    rw [Finset.card_biUnion]
    · have hsum : ∀ w ∈ redWords k (m + 1),
          (match w with
            | [] => ∅
            | b :: _ =>
              (Finset.univ.filter (fun a : Fin k × Bool => a ≠ (b.1, !b.2))).image (fun a => a :: w)).card =
            2 * k - 1 := by
        intro w hw
        have hlen := ((mem_redWords_iff k (m + 1) w).mp hw).2
        rcases w with _ | ⟨b, t⟩
        · simp at hlen
        · rw [Finset.card_image_of_injective _ (fun a1 a2 h => by simpa using h)]
          have hfilt : (Finset.univ.filter (fun a : Fin k × Bool => a ≠ (b.1, !b.2))) =
              Finset.univ.erase (b.1, !b.2) := by
            ext x; simp [and_comm]
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _)]
          simp [Fintype.card_prod, mul_comm]
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, ih (by omega)]
      simp only [Nat.add_sub_cancel]
      ring
    · intro w1 _ w2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      cases w1 with
      | nil => simp at hu1
      | cons b1 t1 =>
        cases w2 with
        | nil => simp at hu2
        | cons b2 t2 =>
          simp only [Finset.mem_image] at hu1 hu2
          obtain ⟨a1, _, rfl⟩ := hu1
          obtain ⟨a2, _, heq⟩ := hu2
          exact hne (List.cons.inj heq).2.symm

theorem OMA.solution : type_of% @OMA.S_mo_127878.main := by
  intro k n hn
  have hset : {g : FreeGroup (Fin k) | g.norm = n} =
      (redWords k n : Set (List (Fin k × Bool))).image FreeGroup.mk := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, mem_redWords_iff]
    constructor
    · intro hnorm
      refine ⟨g.toWord, ⟨FreeGroup.isReduced_toWord, ?_⟩, FreeGroup.mk_toWord⟩
      simpa [FreeGroup.norm] using hnorm
    · rintro ⟨w, ⟨hred, hlen⟩, rfl⟩
      rw [FreeGroup.norm, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hred]
      exact hlen
  rw [hset, Set.ncard_image_of_injOn, Set.ncard_coe_finset, card_redWords k n hn]
  intro w1 hw1 w2 hw2 heq
  have hr1 := ((mem_redWords_iff k n w1).mp hw1).1
  have hr2 := ((mem_redWords_iff k n w2).mp hw2).1
  have h1 : FreeGroup.toWord (FreeGroup.mk w1) = w1 := by
    rw [FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hr1]
  have h2 : FreeGroup.toWord (FreeGroup.mk w2) = w2 := by
    rw [FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hr2]
  rw [← h1, ← h2, heq]
