import OMAStatements.S_mo_441351

open MeasureTheory Set OMA.S_mo_441351

theorem OMA.solution : type_of% @OMA.S_mo_441351.main := by
  refine ⟨fun x => -x, 0, measurable_neg, ?_⟩
  rintro ⟨K, hK⟩
  have hobs : observation (fun x => -x) 0 = fun _ => (0 : ℝ) := by
    ext g
    simp [observation]
  obtain ⟨hmeas, heq⟩ := hK (Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
  rw [hobs, Measure.map_const, Real.volume_univ, lintegral_smul_measure,
    lintegral_dirac' _ hmeas, Real.volume_Ioo] at heq
  simp only [sub_zero, ENNReal.ofReal_one, smul_eq_mul] at heq
  by_cases h0 : K 0 (Set.Ioo 0 1) = 0
  · rw [h0, mul_zero] at heq
    exact one_ne_zero heq
  · rw [ENNReal.top_mul h0] at heq
    exact ENNReal.one_ne_top heq
