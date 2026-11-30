import OMAReductions.R_oeis_a006370_R1_H3_R1

open OMA.S_oeis_a006370

private def affStep (a b : ℕ) : Option (ℕ × ℕ) :=
  if a % 2 = 0 then
    if b % 2 = 0 then some (a / 2, b / 2) else some (3 * a, 3 * b + 1)
  else none

private lemma affStep_spec (a b a' b' q : ℕ) (h : affStep a b = some (a', b')) :
    collatzStep (a * q + b) = a' * q + b' := by
  unfold affStep at h
  split_ifs at h with ha hb
  · injection h with hpair
    injection hpair with ha' hb'
    subst ha'; subst hb'
    have h2a : a = 2 * (a / 2) := by omega
    have h2b : b = 2 * (b / 2) := by omega
    have hsum : a * q + b = 2 * (a / 2 * q + b / 2) := by
      conv_lhs => rw [h2a, h2b]
      ring
    have hev : Even (a * q + b) := ⟨a / 2 * q + b / 2, by omega⟩
    unfold collatzStep
    rw [if_pos hev, hsum, Nat.mul_div_cancel_left _ (by decide)]
  · injection h with hpair
    injection hpair with ha' hb'
    subst ha'; subst hb'
    have h2a : a = 2 * (a / 2) := by omega
    have h2b : b = 2 * (b / 2) + 1 := by omega
    have hsum : a * q + b = 2 * (a / 2 * q + b / 2) + 1 := by
      conv_lhs => rw [h2a, h2b]
      ring
    have hnev : ¬ Even (a * q + b) := by
      rw [Nat.even_iff]
      omega
    unfold collatzStep
    rw [if_neg hnev]
    ring

private def drops (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    match affStep a b with
    | none => false
    | some (a', b') =>
      if a' < 8192 ∧ b' < r then true
      else drops r fuel a' b'

private lemma drops_spec (r fuel a b q : ℕ) (h : drops r fuel a b = true) :
    ∃ k : ℕ, collatzStep^[k] (a * q + b) < 8192 * q + r := by
  induction fuel generalizing a b with
  | zero => simp [drops] at h
  | succ fuel ih =>
    unfold drops at h
    cases hstep : affStep a b with
    | none => rw [hstep] at h; simp at h
    | some p =>
      rcases p with ⟨a', b'⟩
      rw [hstep] at h
      dsimp only at h
      have h1 := affStep_spec a b a' b' q hstep
      split_ifs at h with hlt
      · refine ⟨1, ?_⟩
        simp only [Function.iterate_one, h1]
        have : a' * q ≤ 8192 * q := Nat.mul_le_mul_right q (by omega)
        omega
      · obtain ⟨k, hk⟩ := ih a' b' h
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, h1]
        exact hk

private def residues : List ℕ :=
  [59, 123, 187, 219, 315, 347, 379, 443, 475, 507, 539, 571, 635, 699, 731, 827, 891, 923, 955, 987, 1019, 1083, 1147, 1211, 1243, 1339, 1371, 1403, 1435, 1467, 1499, 1531, 1563, 1595, 1659, 1723, 1755, 1787, 1851, 1915, 1947, 1979, 2011, 2075, 2107, 2171, 2203, 2235, 2267, 2331, 2363, 2395, 2427, 2491, 2523, 2555, 2587, 2619, 2683, 2747, 2779, 2875, 2907, 2939, 2971, 3003, 3035, 3067, 3131, 3195, 3259, 3291, 3387, 3419, 3451, 3483, 3515, 3547, 3579, 3643, 3675, 3707, 3771, 3803, 3835, 3899, 3963, 3995, 4027, 4059, 4091, 4155, 4219, 4251, 4283, 4315, 4411, 4443, 4475, 4507, 4539, 4571, 4603, 4667, 4731, 4795, 4827, 4859, 4923, 4955, 4987, 5019, 5051, 5083, 5115, 5179, 5243, 5275, 5307, 5339, 5371, 5435, 5467, 5499, 5531, 5563, 5595, 5627, 5691, 5723, 5755, 5787, 5819, 5851, 5883, 5947, 5979, 6011, 6043, 6075, 6107, 6203, 6267, 6299, 6331, 6363, 6459, 6491, 6523, 6587, 6619, 6651, 6683, 6715, 6747, 6779, 6843, 6875, 6971, 7003, 7035, 7067, 7099, 7131, 7227, 7259, 7291, 7355, 7387, 7483, 7515, 7547, 7611, 7643, 7675, 7739, 7771, 7803, 7867, 7899, 7995, 8059, 8091, 8123, 8155]

private lemma all_drop : residues.all (fun r => drops r 21 8192 r) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a006370_R1_H3_R1.H1 := by
  intro n _ hmem
  have hd : drops (n % 8192) 21 8192 (n % 8192) = true :=
    List.all_eq_true.mp all_drop (n % 8192) hmem
  have hdiv : 8192 * (n / 8192) + n % 8192 = n := Nat.div_add_mod n 8192
  simpa [hdiv] using drops_spec (n % 8192) 21 8192 (n % 8192) (n / 8192) hd
