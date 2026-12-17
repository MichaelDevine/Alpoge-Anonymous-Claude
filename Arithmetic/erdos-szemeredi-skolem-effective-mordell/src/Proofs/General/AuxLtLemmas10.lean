module
public import Proofs.MvPolynomial.MvpolyMatrixComplex33
public import Proofs.General.AuxLemmas579

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open AuxNs6654

private theorem aux_lt_lem_563 {L L' : ℕ → ℕ} {g : ℕ} (hL : 0 < L g) (hL' : 0 < L' g) :
    0 < auxDef_10351 L L' g :=
  Nat.mul_pos two_pos (Nat.lcm_pos (by norm_num) (Nat.lcm_pos hL hL'))

private theorem aux_lem_23521 {L L' : ℕ → ℕ} {g M : ℕ}
    (h : auxDef_10351 L L' g ∣ M) :
    2 ∣ M ∧ 4 ∣ M ∧ L g ∣ M ∧ L' g ∣ M := by
  have hl : Nat.lcm 4 (Nat.lcm (L g) (L' g)) ∣ M := Dvd.dvd.trans (Dvd.intro_left 2 rfl) h
  have h_step_14446 : Nat.lcm (L g) (L' g) ∣ M := (Nat.dvd_lcm_right _ _).trans hl
  exact ⟨(Dvd.intro _ rfl).trans h, (Nat.dvd_lcm_left _ _).trans hl,
    (Nat.dvd_lcm_left _ _).trans h_step_14446, (Nat.dvd_lcm_right _ _).trans h_step_14446⟩

theorem aux_lem_23576 : auxDef_1212 := by
  intro h_step_18513 hprime h_step_25375 h_step_20144 L L' hB hS g
  obtain ⟨hdesc, h_step_23765⟩ := aux_lt_lem_1123 aux_lem_20757
    aux_lem_13616 aux_lem_6680 aux_lem_5023
    aux_lem_1790 aux_lem_5988
    (fun g M => aux_lem_15564 (g := g) (M := M)) aux_lem_6401
    aux_lem_11914 (fun g M => aux_lem_32033 (g := g) (M := M))
    aux_lem_5401 aux_lem_32180 aux_lem_17862
  refine ⟨aux_lt_lem_563 (hB g).1 (hS g).1, fun M hM hdvd => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact aux_lem_14810 M hM
  obtain ⟨h_step_38452, h4, h_step_30822, h_step_55262⟩ := aux_lem_23521 hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM h_step_38452
  exact aux_lem_5771 aux_lem_3115 hprime h_step_25375
    aux_lem_17469 aux_lem_32227 g M hM hg h2 h_step_38452
    (h_step_18513 aux_lem_4083 aux_lem_11605 h_step_20144 aux_lem_8152 g M hM h4
      ((hB g).2 M hM h_step_30822) ((hS g).2 M hM h_step_55262)
      (aux_lem_15627 aux_lem_28727 g M hM (hdesc g M)
        (h_step_23765 g M hM)))

end aux_sym_5167.aux_sym_6953
