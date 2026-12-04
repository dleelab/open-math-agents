import OMAStatements.S_mo_158484

open CategoryTheory Opposite OMA.S_mo_158484

theorem OMA.solution : type_of% @OMA.S_mo_158484.main := by
  let P : PointSiteᵒᵖ ⥤ Type := (Functor.const PointSiteᵒᵖ).obj ℕ
  have hP : Presheaf.IsSheaf pointTopology P := Presheaf.isSheaf_bot P
  let F : Sheaf pointTopology (Type) := (constantSheaf pointTopology (Type)).obj ℕ
  refine ⟨F, ⟨ℕ, ⟨Iso.refl F⟩⟩, ?_⟩
  haveI : IsIso (toSheafify pointTopology P) := isIso_toSheafify pointTopology hP
  have hsheaf : F.obj ≅ P :=
    (asIso (toSheafify pointTopology P)).symm
  have hfib : pointFiber.obj F ≅ ℕ :=
    ((GrothendieckTopology.pointBotPresheafFiberIso pointObject (Type)).app F.obj).trans
      (hsheaf.app (op pointObject))
  intro hfin
  have : Finite ℕ := Finite.of_equiv _ hfib.toEquiv
  exact not_finite ℕ
