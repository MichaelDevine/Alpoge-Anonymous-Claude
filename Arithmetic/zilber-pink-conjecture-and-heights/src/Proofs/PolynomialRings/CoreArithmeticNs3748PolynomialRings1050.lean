import Proofs.SchemesCurves.CoreArithmeticNs3748CombinatoricsGraphNs820
import Proofs.MatrixLinear.CoreArithmeticNs3748MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.CoreArithmeticNs3748
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 Subring ArtinGaloisNs530 PolynomialRingsNs2190
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {p : ℕ} {v : CoreArithmeticNs226 p} {j j' : Fin W.n} {𝓗 : Set (CoreArithmeticNs1920 D.n ℚ)}
  {l N e : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} (A : W.SchemesCurvesNs726 H N) {R R' U : Type} [CommRing R] [CommRing R'] [CommRing U]

def polynomialRingsDef_1050 (j : Fin W.n) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.schemes_curves_mem_lem_20
def IsCoreArithmeticEqPred1338 (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨_, A.schemes_curves_mem_lem_286 l⟩
theorem polynomial_rings_exists_lem_708 : IsCoreArithmeticEqPred1338 A j (W.i j) = 1 := Subtype.ext (div_self (A.prod_ne_zero_lem_6 j))
theorem primeDef_4 : ∃ b, b * eval₂ (polynomialRingsDef_1050 A j) (IsCoreArithmeticEqPred1338 A j) (W.U j) = 1 ∧ b.1 = (W.h (W.i j) j 1)⁻¹ := ⟨⟨_, (A.convex_measure_le_lem_3748.1 le_rfl).2.2⟩, Subtype.ext
  ((congrArg (_ * ·) (eval₂_comp_left (W.S j).subtype (polynomialRingsDef_1050 A j) (IsCoreArithmeticEqPred1338 A j) _)).trans (inv_mul_cancel₀ (A.gen j).2.1)), rfl⟩
theorem polynomial_rings_mem_lem_396 {T : Subring (W.S j)} (i : ∀ a b, a * b = 1 → b ∈ T → a ∈ T) (k : ∀ a, polynomialRingsDef_1050 A j a ∈ T) (f : ∀ l, IsCoreArithmeticEqPred1338 A j l ∈ T) (a) : a ∈ T := by
  obtain ⟨b, u, w⟩ := primeDef_4 (j := j) A
  obtain ⟨_, m, e⟩ := (A.convex_measure_le_lem_3748 (S := T.map (W.S j).subtype)).2 ⟨⟨fun a => ⟨_, k a, rfl⟩, fun l => ⟨_, f l, rfl⟩⟩,
    ⟨_, i ⟨_, (A.convex_measure_le_lem_3748.1 le_rfl).2.1⟩ N (Subtype.ext (inv_mul_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (natCast_mem T N), rfl⟩,
    _, i _ _ u (eval₂_mem (fun _ _ => k _) f), w⟩ a.2
  exact Subtype.ext e ▸ m
theorem polynomial_rings_eq_lem_6628 {μ ν : W.S j →+* R} (k : ∀ a, μ (polynomialRingsDef_1050 A j a) = ν (polynomialRingsDef_1050 A j a)) (f : ∀ l, μ (IsCoreArithmeticEqPred1338 A j l) = ν (IsCoreArithmeticEqPred1338 A j l)) : μ = ν :=
  RingHom.ext (polynomial_rings_mem_lem_396 A (T := μ.eqLocus ν) (fun a b u (w : _ = _) => left_inv_eq_right_inv (a := μ b) (by rw [← map_mul, u, map_one])
    (by rw [w, ← map_mul, mul_comm, u, map_one])) k f)
theorem polynomial_rings_mem_lem_80 {F : Type} [Field F] {S S' : Subring F} {T : Subring ↥(S ⊔ S')} (h : ∀ a, inclusion le_sup_left a ∈ T)
    (h' : ∀ a, inclusion le_sup_right a ∈ T) (a) : a ∈ T :=
  let ⟨_, m, e⟩ := sup_le (c := T.map (S ⊔ S').subtype) (fun b u => ⟨_, h ⟨b, u⟩, rfl⟩) (fun b u => ⟨_, h' ⟨b, u⟩, rfl⟩) a.2
  Subtype.ext e ▸ m
theorem polynomial_rings_eq_lem_4648 {S : Subring W.F} {a : S} {O} (m : a.1 ∈ IsAbelianHeightsLePred24 W.F O) : IsAlgebraic ℤ a :=
  (isAlgebraic_algHom_iff S.subtype.toIntAlgHom S.subtype_injective).1 (schemes_curves_mem_lem_40 m)

variable {Q : Subring (𝓗 → W.F)} {μ : ↥(W.S j ⊔ IsAbelianHeightsLePred24 W.F (artinGaloisDef_584 v)) →+* Q} {G : Fin (C.r 3) → Q}
variable (μ G j') in
structure PolynomialRingsStruct16 {T : Type} [CommRing T] (lam : Q →+* T) (φ' : W.S j' →+* T) (d : Fin s.m → Derivation ℤ T T) (c : CoreArithmeticNs1920 s.N T) : Prop where
  mor : (W.P j).ArtinGaloisNs82 (lam.comp (μ.comp (inclusion le_sup_left))) (W.P j') φ' d c
  deriv_sum_eq_of_coeff_lem : ∀ (R : Type) [CommRing R] (β : T →+* R) δ, PolynomialRingsNs448 β δ → (∀ b, δ (lam (μ (inclusion le_sup_left ((W.P j).t b)))) = 0) → ∀ r, δ r = 0
  ev : ∀ y β (z : T →+* ℂ) a b w, (∀ q : Q, W.PolynomialRingsNs1928 y (q.1 β) (z (lam q))) → W.PolynomialRingsNs1928 y (W.c j j' β a b) w → z (c a b) = w
  ext : ∀ (R' : Type) [CommRing R'] (η : Q →+* R') (η' : W.S j' →+* R'), ∃ m : CoreArithmeticNs1920 s.N R', ∀ (R : Type) [CommRing R] (Λ : R' →+* R),
    (∀ l, Λ (η (G l)) = Λ (η (G (W.i j'))) * Λ (η' (IsCoreArithmeticEqPred1338 A j' l))) → (∀ a, Λ (η (μ (inclusion le_sup_left (polynomialRingsDef_1050 A j a)))) = Λ (η' (polynomialRingsDef_1050 A j' a))) →
      ∃ β : T →+* R, β.comp lam = Λ.comp η ∧ β.comp φ' = Λ.comp η' ∧ c.map β = m.map Λ
theorem polynomial_rings_eq_of_separable_lem_4 (t : Stab v C e 𝓗) (T : IdealIdealStruct Q μ G) (β : 𝓗) (l) : (G l).1 β = (G (W.i j')).1 β * W.π β (IsCoreArithmeticEqPred1338 A j' l) := by
  have := A.schemes_curves_ne_zero_lem_82 (t _ β.2).1 (A.prod_ne_zero_lem_6 j')
  rw [T.g, T.g]; exact ((congrArg _ (A.schemes_curves_mem_lem_142 (t _ β.2).1 _ l)).trans (by field_simp)).symm
theorem coeff_sum_mem_lem_80 (t : Stab v C e 𝓗) (T : IdealIdealStruct Q μ G) : ∃ (T : Type) (_ : CommRing T) (lam : Q →+* T), ∃ φ' d c, PolynomialRingsStruct16 j' A μ G lam φ' d c := by
  obtain ⟨m, hc, hp⟩ := T.h j'
  have u : IsUnit fun β : 𝓗 => W.h (W.i j) j' β := Pi.isUnit_iff.2 fun β => (A.schemes_curves_ne_zero_lem_90 (t _ β.2).1 (A.prod_ne_zero_lem_6 j)).isUnit
  have u' : IsUnit (inclusion (artin_galois_exists_lem_780 m) ⟨_, m⟩) := let ⟨g, k⟩ := u.exists_right_inv; .of_mul_eq_one ⟨g, 1, by simp [k]⟩ (Subtype.ext k)
  have st : ∀ b, ∀ q ∈ artinGaloisDef_260 m, (fun β => W.d j b (q β)) ∈ artinGaloisDef_260 m := fun b q ⟨n, k⟩ => ⟨n + n, by
    convert sub_mem (mul_mem (pow_mem m n) (T.d b _ k)) (mul_mem (T.d b _ (pow_mem m n)) k) using 1
    ext β; simp only [Pi.mul_apply, Pi.sub_apply, Derivation.leibniz, smul_eq_mul, pow_add]; ring⟩
  let φ' : W.S j' →+* artinGaloisDef_260 m := (Pi.ringHom fun β : 𝓗 => (W.π β : W.F →+* W.F).comp (W.S j').subtype).codRestrict _ fun a => hp a a.2
  let d : Fin s.m → Derivation ℤ (artinGaloisDef_260 m) (artinGaloisDef_260 m) := fun b => .mk' (AddMonoidHom.mk' (fun q => ⟨_, st b q.1 q.2⟩) fun _ _ =>
    Subtype.ext (_root_.funext fun β => map_add (W.d j b) _ _)).toIntLinearMap fun _ _ => Subtype.ext (_root_.funext fun β => (W.d j b).leibniz _ _)
  let pr : 𝓗 → artinGaloisDef_260 m →+* W.F := fun β => (Pi.evalRingHom _ β).comp (artinGaloisDef_260 m).subtype
  have i : ∀ a b, (∀ β, pr β a = pr β b) → a = b := fun a b h => Subtype.ext (_root_.funext h)
  have tensorPower : ∀ r : artinGaloisDef_260 m, ∃ (n : ℕ) (q : Q), inclusion (artin_galois_exists_lem_780 m) ⟨_, m⟩ ^ n * r = inclusion (artin_galois_exists_lem_780 m) q := fun ⟨r, n, k⟩ => ⟨n, ⟨_, k⟩, rfl⟩
  refine ⟨artinGaloisDef_260 m, _, inclusion (artin_galois_exists_lem_780 m), φ', d, of fun a b => ⟨_, (hc a b).1⟩, matrix_linear_prop_lem_398 pr i (fun _ _ _ => rfl) (.of_mul_eq_one
    (of fun a b => ⟨_, (hc a b).2⟩) (Matrix.ext fun a b => i _ _ fun β => (RingHom.map_matrix_mul _ _ a b (pr β)).trans (congrFun₂
      ((mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (A.hk j j' _ _ (t _ β.2).1).1.lie.1)).trans (map_one (pr β).mapMatrix).symm) a b)))
    fun β => ?_, fun R _ β δ k z r => ?_, fun y β z a b w h k => ?_, fun R' _ η η' => ?_⟩
  · rw [show (pr β).comp _ = (W.S j).subtype from RingHom.ext fun a => T.mu _ β]; exact (A.hk j j' _ _ (t _ β.2).1).1
  · have linear_recurrence_eq_lem_486 := artin_galois_eq_zero_lem_824 k (inclusion (artin_galois_exists_lem_780 m))
    have linear_recurrence_eq_lem_500 := artin_galois_eq_zero_lem_824 linear_recurrence_eq_lem_486 μ
    have matrix_linear_mem_lem_1776 := artin_galois_eq_zero_lem_220 T.measurableDef_2.1 linear_recurrence_eq_lem_486 (polynomial_rings_mem_lem_80 (T := tensorKronecker linear_recurrence_eq_lem_500) (log_card_sum_le_lem (A.measurableDef_2 j).1 (artin_galois_eq_zero_lem_824 linear_recurrence_eq_lem_500 _) z) fun a =>
      artin_galois_eq_zero_lem_674 (F := matrixLinearDef_2 W v) (artin_galois_eq_zero_lem_824 linear_recurrence_eq_lem_500 (inclusion le_sup_right)) (polynomial_rings_eq_lem_4648 (S := IsAbelianHeightsLePred24 _ _) a.2))
    obtain ⟨n, q, o⟩ := tensorPower r
    have := (k.2 _ r).symm.trans ((congrArg δ o).trans (matrix_linear_mem_lem_1776 q))
    rw [show δ _ = 0 from (tensorKronecker k).pow_mem (matrix_linear_mem_lem_1776 ⟨_, m⟩) n, zero_mul, add_zero] at this
    exact ((u'.pow n).map β).mul_right_eq_zero.1 this
  · obtain ⟨n, q, o⟩ := tensorPower ⟨_, (hc a b).1⟩
    refine ((u'.map z).pow n).mul_left_cancel (((congrArg (· * _) (map_pow z _ n)).symm.trans (map_mul z _ _).symm).trans ?_)
    exact (congrArg z o).trans ((h q).matrix_linear_eq_of_mvpoly_poly_lem_8 ((congrArg (W.PolynomialRingsNs1928 y · _) (congrArg (pr β) o)).mp (((h ⟨_, m⟩).pow n).mul k)))
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (T.sp.ge trivial : (1 : Q) ∈ _)
  obtain ⟨k, sc⟩ := A.matrix_eq_lem_1402 j'
  obtain ⟨b, hb, -⟩ := primeDef_4 (j := j') A
  choose n q o using fun a b => tensorPower ⟨_, (hc a b).1⟩
  refine ⟨of fun x y => ((∑ l, η (a l) * η' (IsCoreArithmeticEqPred1338 A j' l)) ^ k * η' b) ^ n x y * η (q x y), fun R _ Λ h h' => ?_⟩
  have g1 : Λ (η (G (W.i j'))) * Λ (∑ l, η (a l) * η' (IsCoreArithmeticEqPred1338 A j' l)) = 1 := by
    rw [← map_one Λ, ← map_one η, ← ha]
    simp only [map_sum, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [h l]; ring
  have g2 : Λ ((∑ l, η (a l) * η' (IsCoreArithmeticEqPred1338 A j' l)) ^ k * η' b) * Λ.comp η ⟨_, m⟩ = 1 := by
    rw [show (⟨_, m⟩ : Q) = eval₂ ((μ.comp (inclusion le_sup_left)).comp (polynomialRingsDef_1050 A j)) G (W.U j') from Subtype.ext (_root_.funext fun β =>
      ((eval₂_comp_left ((Pi.evalRingHom _ β).comp Q.subtype) _ _ _).trans (congrArg₂ (eval₂ · · _) (RingHom.ext fun a => T.mu _ β)
        (_root_.funext (T.g · β)))).symm), eval₂_comp_left, show (Λ.comp η).comp _ = (Λ.comp η').comp (polynomialRingsDef_1050 A j') from RingHom.ext h',
      show Λ.comp η ∘ G = _ from _root_.funext h, sc, show eval₂ _ (fun x => Λ (η' (IsCoreArithmeticEqPred1338 A j' x))) _ = _ from
        (eval₂_comp_left (Λ.comp η') _ (IsCoreArithmeticEqPred1338 A j') _).symm, map_mul, map_pow,
      mul_mul_mul_comm, ← mul_pow, mul_comm (Λ _), g1, one_pow, one_mul]
    exact (map_mul (Λ.comp η') _ _).symm.trans ((congrArg _ hb).trans (map_one _))
  obtain ⟨β, f⟩ := artin_galois_eq_lem_9846 m u (Λ.comp η) (.of_mul_eq_one_right _ g2)
  have f' := RingHom.congr_fun f
  refine ⟨β, f, polynomial_rings_eq_lem_6628 A (fun a => (congrArg β (i _ _ fun β => (A.schemes_curves_iff_lem_160 a).trans (T.mu (inclusion le_sup_left (polynomialRingsDef_1050 A j a)) β).symm)).trans ((f' _).trans (h' a)))
    fun l => (IsUnit.of_mul_eq_one _ g1).mul_left_cancel ?_, Matrix.ext fun x y => ?_⟩
  · exact ((congrArg (· * _) (f' _)).symm.trans ((map_mul β _ _).symm.trans (congrArg β (i _ _ fun β => (polynomial_rings_eq_of_separable_lem_4 A t T β l).symm)))).trans
      ((f' _).trans (h l))
  have := (congrArg β (o x y)).trans (f' _)
  rw [map_mul, map_pow, show β _ = _ from f' _] at this
  rw [map_apply, map_apply, of_apply, of_apply, map_mul, map_pow, show Λ (η _) = _ from this.symm, ← mul_assoc, ← mul_pow, g2, one_pow, one_mul]

end PureShimura.PolynomialRingsNs526.CoreArithmeticNs3748
