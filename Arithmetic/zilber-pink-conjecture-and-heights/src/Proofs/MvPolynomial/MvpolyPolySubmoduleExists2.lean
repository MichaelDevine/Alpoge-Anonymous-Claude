import Proofs.MvPolynomial.MvpolyPolySubmodule49
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq56
import Proofs.MvPolynomial.MvpolyMatrixLinIndep7
import Proofs.MvPolynomial.MvpolyPolyMatrix226
import Proofs.MvPolynomial.MvpolyPolyMatrix245

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.K.AuxStruct196
open MvPolynomial aux_sym_6671.W aux_sym_6671.W.AuxNs3346 aux_sym_6671.aux_sym_7188.A aux_sym_6671.aux_sym_10278.AuxNs3009
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {e Δ : ℕ} [IsDomain (aux_sym_7723 Y 1 z)]

theorem aux_sym_3290 (hd : AuxNs6552 Y 1 z e Δ) : ∃ a : Option (Fin (e + 1)) × κ → ℂ, aux_sym_8611 Y z a := by
  classical
  obtain ⟨M, -, m⟩ := proj (τ := Fin (e + 1)) (fun i => aux_sym_3475 Y 1 z (X i)) ((e + 1) * (Δ * (e + 1) ^ e)) (fun M i => by
    obtain ⟨F, aux_sym_1305, f1, -, f2⟩ := aux_decl_297 hd 1 (fun o => o.elim (X i) (aux_sym_4565 M X)) fun o =>
      o.rec (isHomogeneous_X ℂ i) (of_mvpoly_complex_lem_44 1 M X (isHomogeneous_X ℂ))
    rw [mul_one, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from option_eq_lem_20] at f1
    have := option_aeval_eq_zero_of_mvpoly_lem (aux_sym_3475 Y 1 z) (of_complex_lem_267.2 f2)
    simp only [aux_lem_29527] at this
    exact ⟨F, aux_sym_1305, f1, this⟩) Finset.univ
  refine ⟨fun p => p.1.elim 0 fun j => M j p.2, fun T t s => gen T fun i => m T t (fun j => ?_) i (Finset.mem_univ i)⟩
  simpa [aux_sym_4565, aux_sym_8367, L] using s j

theorem aux_sym_1281 (hd : AuxNs6552 Y 1 z e Δ) {γ : Fin (e + 1) → aux_sym_7723 Y 1 z} (hγ : AlgebraicIndependent ℂ γ) {R : ℕ} (r1 : 16 ≤ R) (r2 : e + 1 ≤ R)
    (aux_sym_1252 : Δ * (e + 1) ^ e ≤ R) : ∃ δ ≤ Δ * (e + 1) ^ e, ∃ D : MvPolynomial κ ℂ, D.IsHomogeneous δ ∧ aux_sym_3475 Y 1 z D ≠ 0 ∧
      ∀ x, (aux_sym_53 (aux_sym_3475 Y 1 z)).IsIntegralElem x → ∃ (m : ℕ) (c T : Fin m → _), (∀ a, (T a).totalDegree ≤ (ack 5)^[7] R + R ∧
        aux_sym_2157 (aux_sym_3475 Y 1 z) (T a) D) ∧ x = aux_sym_53 (aux_sym_3475 Y 1 z) (∑ a, T a * c a) / aux_sym_53 (aux_sym_3475 Y 1 z) D := by
  obtain ⟨a, nn⟩ := aux_sym_3290 hd
  let _ := (aeval (aux_sym_8367 Y z a) : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin (e + 1)) ℂ) (aux_sym_7723 Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin (e + 1)) ℂ) (aux_sym_7723 Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 (aux_lem_8853 _ _ hγ nn 0).1
  have : Algebra.IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) (aux_sym_7723 Y 1 z) := ⟨nn.int⟩
  have : Algebra.FiniteType ℂ (aux_sym_7723 Y 1 z) := .of_surjective (aux_sym_3475 Y 1 z) aux_surjective_lem_44
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial (Fin (e + 1)) ℂ) (aux_sym_7723 Y 1 z)
  have : Module.Finite (MvPolynomial (Fin (e + 1)) ℂ) (aux_sym_7723 Y 1 z) := Algebra.IsIntegral.finite
  obtain ⟨b, hb⟩ := aux_sym_4696 (P := MvPolynomial (Fin (e + 1)) ℂ) (fun i => aux_sym_3475 Y 1 z (X i)) fun T hT => gen (T.restrictScalars ℂ) hT
  obtain ⟨-, n, n1, H, aux_sym_1403, aux_sym_3308⟩ := aux_decl_78 hd _ hγ 1 (L (aux_sym_1666 a b)) (fun o => by rw [option_eq_lem_20]; exact of_complex_lem_971 _ o) nn
  have tr : ∀ H, (optionEquivLeft ℂ _ H).aeval (aux_sym_3475 Y 1 z (L (aux_sym_1666 a b) none)) = aux_sym_3475 Y 1 z (aeval (L (aux_sym_1666 a b)) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have hb := hb (aux_sym_3475 Y 1 z (L (aux_sym_1666 a b) none)) (by
    simp only [L, map_sum, algebraMap_smul, ← smul_eq_C_mul, map_smul]
    rfl) (aux_sym_53 (aux_sym_3475 Y 1 z) (L (aux_sym_1666 a b) none)) rfl
  have aux_sym_6253 := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin (e + 1)) ℂ) (aux_sym_3475 Y 1 z (L (aux_sym_1666 a b) none))
  have ir := minpoly.irreducible aux_sym_6253
  have z0 := (tr H).trans ((aux_sym_3308 H).2 dvd_rfl)
  rw [Polynomial.eq_of_monic_of_associated (minpoly.monic aux_sym_6253) aux_sym_1403.mon (associated_of_dvd_dvd (minpoly.isIntegrallyClosed_dvd aux_sym_6253 z0) (by
    obtain ⟨F, hF⟩ := (optionEquivLeft ℂ _).surjective (minpoly (MvPolynomial (Fin (e + 1)) ℂ) (aux_sym_3475 Y 1 z (L (aux_sym_1666 a b) none)))
    rw [← hF]
    exact map_dvd _ ((aux_sym_3308 F).1 (by rw [← tr, hF, minpoly.aeval]))))] at hb ir
  have t2 : ∀ H, (optionEquivLeft ℂ _ H).aeval (aux_sym_53 (aux_sym_3475 Y 1 z) (L (aux_sym_1666 a b) none)) = aux_sym_53 (aux_sym_3475 Y 1 z) (aeval (L (aux_sym_1666 a b)) H) := fun H =>
    (Polynomial.aeval_algebraMap_apply _ _ _).trans (congrArg _ (tr H))
  have fa : ∀ g, aux_sym_53 (aux_sym_3475 Y 1 z) (aeval (fun j => L a (some j)) g) = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ g := fun g =>
    (congrArg (algebraMap (aux_sym_7723 Y 1 z) _) (comp_aeval_apply _ (aux_sym_3475 Y 1 z) g)).trans (IsScalarTower.algebraMap_apply _ (aux_sym_7723 Y 1 z) _ g).symm
  have no := mvpoly_poly_le_of_alg_hom_lem (b := (ack 5)^[7] R) (aux_sym_53 (aux_sym_3475 Y 1 z) (L (aux_sym_1666 a b) none)) _ r1 (by simpa using r2) (FaithfulSMul.algebraMap_injective _ _)
    aux_sym_1403.mon ir (by rw [aux_sym_1403.deg]; omega) (fun i => (aux_sym_1403.co i).totalDegree_le.trans (by omega)) ((t2 H).trans (aux_lem_11293.2 ((aux_sym_3308 H).2 dvd_rfl))) le_rfl
  rw [← mvpoly_complex_eq_of_option_lem_2, t2] at hb no
  refine ⟨n - 1, by omega, _, aeval_of_mvpoly_complex_lem_5 (aux_sym_1666 a b) (IsHomogeneous.pderiv (i := none) (φ := H) (by
    simpa only [option_eq_lem_20, mul_one, IsHomogeneous] using aux_sym_1403.hom)), fun e0 => ?_, fun x ⟨p, p1, p2⟩ => ?_⟩
  · have h1 := map_dvd (optionEquivLeft ℂ _) ((aux_sym_3308 _).1 e0)
    have h2 := (aux_sym_1403.deg ▸ aux_sym_1403.pos).ne'
    rw [mvpoly_complex_eq_of_option_lem_2] at h1
    exact h2 (Polynomial.derivative_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  have hx : IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) x := isIntegral_trans (A := aux_sym_7723 Y 1 z) x
    ⟨p.map (aux_sym_3475 Y 1 z).toRingHom, p1.map _, (Polynomial.eval₂_map _ _ _).trans p2⟩
  obtain ⟨g, rfl⟩ := hb x hx
  obtain ⟨m, c, w, rfl⟩ := Submodule.mem_span_set'.1 (no g hx)
  refine ⟨m, fun t => aeval (fun j => L a (some j)) (c t), fun t => ∑ i, aeval (fun j => L a (some j)) ((w t).1 i) *
    L (aux_sym_1666 a b) none ^ (i : ℕ), fun t => ⟨totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (add_le_add
      ((aux_decl_830 (fun j => of_complex_lem_971 a _) _).trans ((w t).2.2 i)) (((of_complex_lem_971 _ _).pow _).totalDegree_le.trans ?_)), ?_⟩, congrArg (· / _) ?_⟩
  · have := i.2.trans_eq aux_sym_1403.deg
    omega
  · obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := (w t).2.1
    refine ⟨q.map (aeval fun j => L a (some j)).toRingHom, aux_sym_1323.map _, ?_⟩
    rw [Polynomial.eval₂_map, show RingHom.comp _ _ = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ from RingHom.ext fa]
    simpa only [map_sum, map_mul, map_pow, fa, Algebra.smul_def] using aux_sym_1492
  · simp only [map_sum, map_mul, map_pow, fa, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, map_mul]; ring

theorem aux_lem_31794 : auxDef_12942 fun e Δ => (ack 5)^[8] (Δ * (e + 1) ^ e + e + 16) := by
  intro e Δ A κ _ Y z aux_sym_4779 hd ⟨M, ind⟩
  have : IsDomain (aux_sym_7723 Y 1 z) := aux_lem_17630 aux_sym_4779 (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨δ, h_step_52365, D, d, d0, h⟩ := aux_sym_1281 (Y := Y) (z := z) (R := Δ * (e + 1) ^ e + e + 16) hd ((aux_iff_lem_877 (g := L fun p => M p.1 p.2) (of_complex_lem_971 _)).2 (by
    simp only [eval_eq_of_complex_lem_11]; exact ind)) (by omega) (by omega) (by omega)
  have zc : ∀ y ∈ Y, ∀ l : ℂ, l • z y ∈ aux_sym_1100 Y 1 z := fun y m l P hP => hP _ ⟨y, m, l, by simp [funext_iff]⟩
  refine ⟨δ, D, h_step_52365, d, by simpa using mt (eval_iff_of_mvpoly_complex_lem_4 d).2 d0, fun k f i P Q ⟨H, h1, h2, h3⟩ hP hQ ⟨y₀, m₀, q₀⟩ hf => ?_⟩
  have q0 : aux_sym_3475 Y 1 z Q ≠ 0 := fun c => q₀ ((eval_iff_of_mvpoly_complex_lem_4 hQ).1 c y₀ m₀)
  obtain ⟨m, j, c, T, t1, t2⟩ := mvpoly_complex_eq_zero_lem (fun P => eval_iff_of_mvpoly_complex_lem_5) aux_lem_22779 d d0 h hP hQ q0 ((mvpoly_poly_iff_lem_6 q0).2 ⟨H, h1, aux_iff_lem_883.2 (by
    rintro _ ⟨y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * z y o) = l • z y by simp [funext_iff], ← Polynomial.eval₂_at_apply,
      show eval (l • z y) P = eval (l • z y) Q * (l ^ k * f y) by rw [aux_eq_lem_10476 hP, aux_eq_lem_10476 hQ, ← hf y hy]; ring]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ ((AuxNs6496.aux_sym_3318 (RingHom.id ℂ) (fun m => (h2 m).1) l (f y) (z y)).trans
      (mul_eq_zero_of_right _ (h3 y hy))))⟩)
  refine ⟨m, j, c, T, fun a => ?_, fun y hy q => mul_right_cancel₀ q ?_⟩
  · obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := t1 a
    obtain ⟨G, g1, g2⟩ := (mvpoly_poly_iff_lem_6 d0).1 aux_sym_6135
    refine ⟨a1.trans ?_, a2, a3, aux_sym_6438, aux_sym_6671.aux_sym_6529.AuxNs5161.hint g1 fun y hy l aux_sym_7933 => ?_⟩
    · have : _ ≤ _ := Function.id_le_iterate_of_id_le (f := ack 5) (fun n => (lt_ack_right 5 n).le) 7 (Δ * (e + 1) ^ e + e + 16)
      exact ((Nat.add_le_add_left this _).trans ((two_mul _).ge.trans (Nat.le_add_right _ 3))).trans
        ((aux_sym_1197 2 _).2.trans (Function.iterate_succ_apply' _ 7 _).ge)
    · have := (aux_decl_294 (eval (l • z y)) G (T a) D (by rw [aux_eq_lem_10476 d]; exact mul_ne_zero (pow_ne_zero _ aux_sym_7933) hy.2)).1
        (eval_iff_of_mvpoly_complex_lem_5.1 g2 _ (zc y hy.1 l))
      rwa [aux_eq_lem_10476 d, aux_eq_lem_10476 aux_sym_6438, pow_add, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ aux_sym_7933), mul_div_assoc] at this
  · have := eval_iff_of_mvpoly_complex_lem_5.1 t2 _ (zc y hy 1)
    simp only [one_smul, map_sub, map_mul, map_sum, ← hf y hy] at this
    linear_combination this

end aux_sym_4729.K.AuxStruct196
