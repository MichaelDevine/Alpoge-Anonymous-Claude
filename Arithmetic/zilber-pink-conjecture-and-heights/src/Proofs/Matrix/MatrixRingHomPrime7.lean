import Proofs.MvPolynomial.MvpolyMatrixDetEq61
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.MvPolynomial.MvpolyPolyLaurent12
import Proofs.Matrix.MatrixIdealRingHom7
import Proofs.Matrix.MatrixIdealRingHom6
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_1455
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 auxDef_12172 aux_sym_3127 AuxNs2220)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L N d k : ℕ} {α β : aux_sym_5046 D.n ℚ} {y y' : aux_sym_3583 D.n ℝ} {E E' : AuxStruct153 e}
  {κ κ' : aux_sym_5046 D.n (aux_sym_1633 p)}
section
variable {a a' : aux_sym_9729 e L} {ξ aux_sym_444 Γ}
variable (aux_sym_7314 : auxDef_6781) {φ : a.R →+* a.R} (l : AuxNs6498.Lift a φ) {x : a.R →+* e.W}
include aux_sym_7314 l
end
variable {a a' : aux_sym_9729 e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : aux_sym_10430 D D p e.δ ∧ auxDef_12172 e.w D e.δ) (m : a ∈ e.𝒜 3) (l : AuxNs6498.Lift a φ)
  (f : AuxNs6498.AuxNs6441 (e.Φ a φ))
include h3 hδ m l f
variable (aux_sym_6833 : aux_sym_6671.E.AuxStruct65 D) (m' : a' ∈ e.𝒜 3)
include aux_sym_6833 m'
omit h3 hδ m l f aux_sym_6833 m' in
theorem aux_lem_4011 (aux_sym_7314 : auxDef_6781) (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (aux_sym_8571 : auxDef_13442) (aux_sym_638 : auxDef_7714) (aux_sym_2827 : ringHomDef_26) (aux_sym_1110 : auxDef_3472) : auxDef_11567 := fun D 𝒞 g s => by
  obtain ⟨c1, _, aux_sym_638⟩ := aux_sym_638 D 𝒞 g s
  obtain ⟨c2, -, aux_sym_2827⟩ := aux_sym_2827 D 𝒞 g s
  obtain ⟨aux_sym_10146, -, aux_sym_1110⟩ := aux_sym_1110 D 𝒞 g s
  obtain ⟨aux_sym_10046, -, K⟩ := aux_lem_19660 (aux_lem_30201 (aux_sym_10933.aux_lem_14530 ty nat aux_sym_7426)) D 𝒞 g s
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046, by omega, fun p _ e u l N α aux_sym_1573 => ?_⟩
  have c := Nat.coprime_one_left p
  have one : AuxStruct26 D p 1 := ⟨1, c, aux_lem_5485⟩
  replace K : aux_sym_10933.AuxStruct224 p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, aux_sym_4369, -⟩, aux_sym_638⟩ := aux_sym_638 p e u (by omega)
  replace aux_sym_2827 := aux_sym_2827 p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, h_step_25023, -⟩ := id aux_sym_1573
  replace aux_sym_1110 := aux_sym_1110 p e u (by omega) N α D.y₀ 1 1 α aux_sym_1573 one one (by simp) hα 1 c
  have aux_sym_6833 := (aux_sym_8571 D _ s e.aux_sym_7269).1
  obtain ⟨-, P, -, h_step_27737, -⟩ := aux_sym_7314.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.fld_1150.cover 1 (aux_sym_79 1 D.y₀) c (by rw [aux_lem_7875]; exact aux_lem_8419 o₁)
  obtain ⟨φ₀, l₀⟩ := aux_sym_10933.aux_exists_lem_184 e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.fld_1150.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.fld_1150.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c aux_lem_5485 u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.fld_1150.cover 1 (aux_sym_79 α (aux_sym_79 1 D.y₀)) c (by rw [aux_lem_7875]; exact aux_lem_8419 h_step_25023)
  obtain ⟨φ₁, l₁⟩ := aux_sym_10933.aux_exists_lem_184 e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := aux_sym_1110 a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, aux_sym_444, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.fld_1150.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← aux_sym_4074, RingHom.comp_apply, ← eq_of_ring_hom_lem_158]
    exact ((aux_sym_2827 a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, aux_sym_9445, rfl, rfl, t⟩ := aux_sym_1110 a m a' m' ξ aux_sym_444 E E' o o'
  obtain ⟨aux_sym_6886, h_step_43865, cm, -, off, -⟩ := aux_sym_2827 a m a' m' N _ U x x' Γ fa
  have aux_sym_5621 : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp aux_sym_9445
  obtain ⟨_, _, v, t'⟩ := off _ aux_sym_5621
  obtain ⟨w, ε, k, h_step_49238, h_step_35845, -, h_step_31865⟩ := aux_sym_638 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => aux_injective_lem_273 e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := aux_lem_2095 aux_sym_7314 l K m f fun G b => aux_lem_16016 h_step_49238.1 h_step_35845 (aux_lem_29681 _) (h_step_31865 G b)
  obtain ⟨h', b'⟩ := aux_lem_2095 aux_sym_7314 l' K m' f' (x := z.comp x') fun G b' => of_det_lem_7 (aux_decl_667 h_step_43865 z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (aux_sym_9398 q t1 t).ne_zero (((aux_decl_329 e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P h_step_27737 b b') ▸ aux_sym_3805 (aux_decl_667 (aux_decl_667 h_step_43865 z) _) (aux_decl_667 (aux_decl_311.1 f) _))
  exact ⟨aux_decl_137 aux_sym_6833 t t' v, aux_decl_48 K.hp.2 aux_sym_4369.del m l f aux_sym_6833 m' (of_prime_lem_86 aux_decl_168 ev) t fun r k => by
    have := aux_eq_lem_13763 (e.ι.comp z) U.j x x' Γ r
    rw [aux_sym_5621] at this
    rw [← this, aux_lem_465 U.pad fun i => aux_sym_6886 i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    aux_sym_8244 K.hp.2 aux_sym_4369.del m l f aux_sym_6833 m' aux_sym_7314 l' f' t h h' (cm _ _ z _ _ P h_step_27737 b b')⟩
end aux_sym_6671.aux_sym_6390.aux_sym_1455
