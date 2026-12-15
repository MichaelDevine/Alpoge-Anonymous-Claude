import Proofs.AbelianHeights.CoreArithmeticNs1658MvpolyPolyDvd
import Proofs.MatrixLinear.CoreArithmeticNs1658DiffDerivEq
import Proofs.SchemesCurves.CoreArithmeticNs626Ext

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.CoreArithmeticNs1658
open Matrix NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 MatrixLinearNs2568
open Subring (inclusion closure)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {y : IsPolynomialRingsEqPred490 D.n ℝ} {S S' T : Subring W.F} {O O' : Subring ℂ}
  {L M M' d l N p : ℕ} {i : Fin (C.r 3)} {j j' : Fin W.n} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {ι B : Type} [CommRing B]

theorem matrix_eq_lem_1332 {n : ℕ} {a b c : CoreArithmeticNs1920 n ℚ} : Eqv p M a b → Eqv p M b c → Eqv p M a c := fun ⟨k, X, e⟩ ⟨k', Y, e'⟩ =>
  ⟨k + k', (p : ℤ) ^ k' • X + (p : ℤ) ^ k • Y, Matrix.ext fun i j => by
    have u := congrFun₂ e i j
    have w := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at u w ⊢
    push_cast
    linear_combination (p : ℚ) ^ k' * u + (p : ℚ) ^ k * w⟩
theorem schemes_curves_le_lem_164 (r : ℚ) : (r : W.F) ∈ IsAbelianHeightsLePred24 W.F ⊤ := ⟨r, trivial, map_ratCast _ r⟩
theorem schemes_curves_le_lem_10 (h : ∀ r : ℚ, (r : W.F) ∈ T) : IsAbelianHeightsLePred24 W.F ⊤ ≤ W.artinGaloisDef_822 T := abelian_heights_le_lem_778 fun c _ =>
  (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict T h) _ (Subsingleton.elim _ _)
theorem schemes_curves_mem_lem_300 (o : W.CoreArithmeticNs112 O L i T) (q : ∀ r : ℚ, (r : W.F) ∈ T) (f : ∀ l, W.f i l ∈ T) {F : Type} [Field F] [IsAlgClosed F] (ε : T →+* F)
    (k : Subfield F) (c : ∀ x, IsIntegral k x → x ∈ k) (m : ∀ l, ε ⟨_, f l⟩ ∈ k) (a : T) : ε a ∈ k := by
  obtain ⟨χ, e⟩ := ArtinGaloisNs1838.CoreArithmeticNs626.ext (inclusion (schemes_curves_le_lem_326 (S := T))) (fun b => let ⟨P, u, z⟩ := b.2
    ⟨P, u, Subtype.ext ((Polynomial.hom_eval₂ P _ (W.artinGaloisDef_822 T).subtype b).trans z)⟩) ε fun b u => by
      rw [show b = 0 from Subtype.ext (congrArg Subtype.val u :), map_zero]
  obtain ⟨h, hm, -, h0, hi, ha⟩ := abelian_heights_ne_zero_lem_336 o
  have z : W.Z ⊤ i ≤ W.artinGaloisDef_822 T := schemes_curves_le_lem_160 (schemes_curves_le_lem_10 q) fun l => schemes_curves_le_lem_326 (f l)
  have t : ∀ b : W.artinGaloisDef_822 T, b.1 ∈ W.artinGaloisDef_822 (W.Z ⊤ i) → χ b ∈ k := fun b u => c _ (schemes_curves_le_lem_80 z χ k.toSubring (fun r => by
    obtain ⟨x, w, v⟩ := schemes_curves_le_lem_160 (S := (k.toSubring.comap χ).map (W.artinGaloisDef_822 T).subtype) (fun x w => ⟨⟨x, schemes_curves_le_lem_10 q w⟩, c _ (schemes_curves_le_lem_80
      (S := (Rat.castHom W.F).range) (fun _ ⟨r, v⟩ => v ▸ schemes_curves_le_lem_326 (q r)) χ k.toSubring (by
        rintro ⟨_, r, rfl⟩
        exact (eq_ratCast (χ.comp ((Rat.castHom W.F).codRestrict _ fun r => schemes_curves_le_lem_326 (q r))) r).symm ▸ SubfieldClass.ratCast_mem k r)
      (schemes_curves_le_lem_10 (T := (Rat.castHom W.F).range) (fun r => ⟨r, rfl⟩) w)), rfl⟩) (fun l => ⟨inclusion schemes_curves_le_lem_326 ⟨_, f l⟩, Subring.mem_comap.2 (e _ ▸ m l), rfl⟩) r.2
    exact (Subtype.ext v : x = inclusion z r) ▸ Subring.mem_comap.1 w) u)
  obtain ⟨n, u⟩ := ha a.2
  have w := t (⟨h, schemes_curves_le_lem_132 z hm⟩ ^ n * inclusion schemes_curves_le_lem_326 a) u
  have v : χ ⟨h, schemes_curves_le_lem_132 z hm⟩ ≠ 0 := ((IsUnit.of_mul_eq_one ⟨_, schemes_curves_le_lem_132 (sup_le schemes_curves_le_lem_326 (schemes_curves_le_lem_10 q)) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map χ).ne_zero
  rw [map_mul, map_pow, e] at w
  exact inv_mul_cancel_left₀ (pow_ne_zero n v) (ε a) ▸ mul_mem (inv_mem (pow_mem (t _ hm) n)) w
def CoreArithmeticNs1746 (r : W.S j ≤ S) (e : Fin s.m → MatrixLinearRingNs4 S) : Prop :=
  ∀ (R : Type) [CommRing R] (φ : S →+* R) (δ : MatrixLinearRingNs4 R) a, δ (φ a) = ∑ l, δ (φ (inclusion r ((W.P j).t l))) * φ (e l a)
theorem CoreArithmeticNs1746.eq {r : W.S j ≤ S} {e} (h : CoreArithmeticNs1746 r e) {φ : S →+* B} {δ : MatrixLinearRingNs4 B} {l}
    (k : ∀ b, δ (φ (inclusion r ((W.P j).t b))) = if l = b then 1 else 0) (a) : δ (φ a) = φ (e l a) := by simp [h B φ δ a, k]

variable (j j') (α : ι → CoreArithmeticNs1920 D.n ℚ) (ω : AlgebraicNumbers)
structure MatrixLinearNs1892 (pr : ι → B →+* W.F) (μ : S →+* B) (μ' : S' →+* B) (ρ : ℚ →+* B) (c : CoreArithmeticNs1920 s.N B) (c' w : B) (δ : Fin s.m → MatrixLinearRingNs4 B) : Prop where
  inj : ∀ b, (∀ i, pr i b = 0) → b = 0
  m : ∀ i, (pr i).comp μ = S.subtype
  m' : ∀ i, (pr i).comp μ' = (W.π (α i) : W.F →+* W.F).comp S'.subtype
  polynomial_rings_eq_of_matrix_lem_166 : ∀ i, c.map (pr i) = W.c j j' (α i)
  submodule_eq_lem_196 : ∀ i, pr i w = algebraMap _ _ ω
  finrankDef_12 : ∀ i l b, pr i (δ l b) = W.d j l (pr i b)
  un : c' * c.det = 1
def CoreArithmeticNs3620 (μ : S →+* B) (μ' : S' →+* B) (ρ : ℚ →+* B) (c : CoreArithmeticNs1920 s.N B) (c' w : B) : Prop :=
  ∀ T : Subring B, (∀ a, μ a ∈ T) → (∀ a, μ' a ∈ T) → (∀ a, ρ a ∈ T) → (∀ a b, c a b ∈ T) → c' ∈ T → w ∈ T → ∀ b, b ∈ T
variable {j j' α ω} {pr : ι → B →+* W.F} {μ : S →+* B} {μ' : S' →+* B} {ρ : ℚ →+* B} {c : CoreArithmeticNs1920 s.N B} {c' w : B} {δ : Fin s.m → MatrixLinearRingNs4 B}
  (A : W.SchemesCurvesNs726 H N)
section
variable (z : MatrixLinearNs1892 j j' α ω pr μ μ' ρ c c' w δ) (i : ι)
include z
theorem MatrixLinearNs1892.core_arithmetic_prop_lem_12 : S ≤ (pr i).range ∧ W.pS (α i) S' ≤ (pr i).range ∧ ∀ r : ℚ, (r : W.F) ∈ (pr i).range :=
  ⟨fun a m => ⟨_, RingHom.congr_fun (z.m i) ⟨a, m⟩⟩, fun _ ⟨a, m, e⟩ => ⟨_, (RingHom.congr_fun (z.m' i) ⟨a, m⟩).trans e⟩,
    fun r => ⟨_, eq_ratCast ((pr i).comp ρ) r⟩⟩
theorem MatrixLinearNs1892.le (g : CoreArithmeticNs3620 μ μ' ρ c c' w) (h : S ≤ T) (h' : W.pS (α i) S' ≤ T) (k : IsAbelianHeightsLePred24 W.F ⊤ ≤ T) (u : ∀ a b, W.c j j' (α i) a b ∈ T)
    (u' : (W.c j j' (α i)).det⁻¹ ∈ T) : (pr i).range ≤ T := by
  rintro _ ⟨b, rfl⟩
  have e : pr i c' = (W.c j j' (α i)).det⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← z.polynomial_rings_eq_of_matrix_lem_166, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul, z.un, map_one])
  refine g (T.comap (pr i)) (fun a => ?_) (fun a => ?_) (fun r => ?_) (fun a b => ?_) ?_ ?_ b <;> rw [Subring.mem_comap]
  exacts [(show pr i (μ a) = a from RingHom.congr_fun (z.m i) a) ▸ h a.2, h' ⟨a, a.2, (RingHom.congr_fun (z.m' i) a).symm⟩,
    k ⟨r, trivial, (map_ratCast _ r).trans (eq_ratCast ((pr i).comp ρ) r).symm⟩, (show pr i (c a b) = _ from congrFun₂ (z.polynomial_rings_eq_of_matrix_lem_166 i) a b) ▸ u a b, e ▸ u',
    k ⟨ω, trivial, (z.submodule_eq_lem_196 i).symm⟩]
include A
variable (r : W.S j ≤ S) (r' : W.S j' ≤ S')
omit i in
theorem MatrixLinearNs1892.artinGaloisDef_16 (k : ∀ i, ArtinGaloisNs3002 D D d (α i)) : (W.P j).ArtinGaloisNs82 (μ.comp (inclusion r)) (W.P j') (μ'.comp (inclusion r')) δ c :=
  matrix_linear_prop_lem_2522 z.inj z.finrankDef_12 ((isUnit_iff_isUnit_det c).2 (.of_mul_eq_one_right _ z.un)) fun i => by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, z.m, z.m', z.polynomial_rings_eq_of_matrix_lem_166]; exact (A.hk j j' d _ (k i)).1
include r r'
theorem MatrixLinearNs1892.polynomial_rings_le_of_nat_deg_lem (reg : LinIndepAbsStruct) (g : CoreArithmeticNs3620 μ μ' ρ c c' w) (k : ArtinGaloisNs3002 D D d (α i)) (o : W.CoreArithmeticNs112 O L (W.i j) S) (o' : W.CoreArithmeticNs112 O L (W.i j') S') :
    (pr i).range ≤ W.artinGaloisDef_822 (S ⊔ W.pS (α i) S' ⊔ IsAbelianHeightsLePred24 W.F ⊤) ∧ W.CoreArithmeticNs112 ⊤ (L * d ^ 2) (W.i j) (pr i).range := by
  obtain ⟨h, q⟩ := (reg D C s K W _ H N A j j').2.2 d _ k
  have e := inf_le_inf (schemes_curves_le_lem_42 (W := W) (mul_dvd_mul_right o.1.2 (d ^ 2))) (schemes_curves_le_lem_360 (sup_le_sup_right
    (sup_le_sup r (show W.pS (α i) _ ≤ W.pS (α i) _ from fun _ ⟨a, m, e⟩ => ⟨a, r' m, e⟩)) (IsAbelianHeightsLePred24 W.F ⊤)))
  have t := le_inf_iff.1 (z.le i g (le_inf (o.2.1.trans (schemes_curves_le_lem_42 (dvd_mul_right _ _))) ((le_sup_left.trans le_sup_left).trans schemes_curves_le_lem_326))
    (le_inf (fun _ ⟨a, m, e⟩ => e ▸ A.schemes_curves_mem_lem_222 k (o'.2.1 m)) ((le_sup_right.trans le_sup_left).trans schemes_curves_le_lem_326))
    (le_inf schemes_curves_le_lem_362 (le_sup_right.trans schemes_curves_le_lem_326)) (fun a b => e ((q ⊤ h).1 a b).2) (by
      rw [← Ring.inverse_eq_inv, ← det_nonsing_inv]; exact det_card_mem_of_submodule_matrix_lem fun a b => e ((q ⊤ h).1 a b).1))
  exact ⟨t.2, abelian_heights_prop_lem_690 A k o o' (A.prod_ne_zero_lem_6 j) (A.prod_ne_zero_lem_6 j') (fun l => r' (A.schemes_curves_mem_lem_286 l)) ⟨mul_pos o.1.1 (pow_pos k.1 2), o.1.2.mul_right _⟩
    (dvd_mul_right _ _) dvd_rfl (z.core_arithmetic_prop_lem_12 i).1 (z.core_arithmetic_prop_lem_12 i).2.1 t.1 t.2⟩
theorem MatrixLinearNs1892.ev (g : CoreArithmeticNs3620 μ μ' ρ c c' w) (k : ArtinGaloisNs3002 D D d (α i)) {ε ε'} (h : W.ArtinGaloisNs1088 y ε) (h' : W.ArtinGaloisNs1088 (mvpoly_poly_eq_lem_4 (α i) y) ε') : ∃ x : B →+* ℂ,
    ε = x.comp μ ∧ ε' = x.comp μ' ∧ x w = ω ∧ W.E j' (mvpoly_poly_eq_lem_4 (α i) y) * coeff_deg_sum_mem_lem (α i) = c.map x * W.E j y := by
  have m := h.convex_measure_mem_lem_12
  obtain ⟨c₀, e, q⟩ := (A.hk j j' d _ k).2 y m (r.trans h.le) (r'.trans h'.le)
  obtain ⟨⟨G, u⟩, t, -⟩ := A.fr j' _ _ (h'.tensor_liouville_le_lem_2 r')
  obtain ⟨X, t⟩ := finrank_submodule_matrix_eq_lem (t G u).1.1
  have n : c₀.det ≠ 0 := fun n => by
    have : G * c₀ * (W.E j y * coeff_deg_sum_mem_lem (α i)⁻¹ * X) = 1 := by
      rw [← t, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, ← q, Matrix.mul_assoc G, Matrix.mul_assoc _ (coeff_deg_sum_mem_lem _), ← matrix_eq_lem_2252,
        core_arithmetic_eq_lem_13728 k, matrix_mem_lem_142, Matrix.mul_one]
    simpa [n] using congrArg det this
  let artinGaloisDef_1328 : CoreArithmeticNs1920 s.N (W.L y) := of fun a b => ⟨_, (e a b).convex_measure_mem_lem_12⟩
  have v := (A.loc y m).2 artinGaloisDef_1328.det (by rw [RingHom.map_det, show (W.ev y).mapMatrix artinGaloisDef_1328 = c₀ from Matrix.ext fun a b => (e a b).2.2]; exact n)
  rw [show artinGaloisDef_1328.det.1 = (W.c j j' (α i)).det from (W.L y).subtype.map_det artinGaloisDef_1328] at v
  obtain ⟨x, P⟩ : ∃ x : (pr i).range →+* ℂ, W.ArtinGaloisNs1088 y x := Exists.intro _ <| artin_galois_eq_of_prime_lem_122 m (z.le i g h.le (fun _ ⟨a, b, e⟩ => e ▸ ((A.pull d _ k y m _ _).2 (h' ⟨a, b⟩)).convex_measure_mem_lem_12) (abelian_heights_le_lem_778 fun c _ => (A.polynomial_rings_iff_lem_382 m c).convex_measure_mem_lem_12)
    (fun a b => (e a b).convex_measure_mem_lem_12) v)
  have P : ∀ b a, pr i b = a → W.PolynomialRingsNs1928 y a _ := fun b a e => (congrArg (W.PolynomialRingsNs1928 y · _) e).mp (P ((pr i).rangeRestrict b))
  exact ⟨x.comp (pr i).rangeRestrict, RingHom.ext fun a => (h a).matrix_linear_eq_of_mvpoly_poly_lem_8 (P _ _ (RingHom.congr_fun (z.m i) a)),
    RingHom.ext fun a => (h' a).matrix_linear_eq_of_mvpoly_poly_lem_8 ((A.pull d _ k y m _ _).1 (P _ _ (RingHom.congr_fun (z.m' i) a))), (P _ _ (z.submodule_eq_lem_196 i)).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.polynomial_rings_iff_lem_382 m ω),
    q.trans (congrArg (· * _) (Matrix.ext fun a b => (e a b).matrix_linear_eq_of_mvpoly_poly_lem_8 (P _ _ (congrFun₂ (z.polynomial_rings_eq_of_matrix_lem_166 i) a b))))⟩
end
include A
theorem val_iff_lem_160 (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) {r : W.S j ≤ S} (e : (inclusion r).Etale) : ∃ e, CoreArithmeticNs1746 r e ∧ ∀ l (a : S), W.d j l a = e l a := by
  obtain ⟨⟨e, h⟩, k⟩ := deriv_sum_eq_of_coeff_lem _ _ _ ((((schemes_curves_eq_lem_1186 _ _ _ (A.measurableDef_2 j).1).2.2.2.1 S (inclusion r)).1).2 e)
  have t : CoreArithmeticNs1746 r e := fun R _ φ δ => (k e h).2 R φ _ (matrix_linear_exists_lem_972 φ δ)
  exact ⟨e, t, fun l => t.eq (φ := S.subtype) fun b => ((A.measurableDef_2 j).2.2.2.1 l _).symm.trans (by
    rw [((A.measurableDef_2 j).2.1.dt l b).1]; split_ifs <;> rfl)⟩
theorem combinatoricsGraphDef_40 (k : ∀ i, ArtinGaloisNs3002 D D d (α i)) (r : W.S j ≤ S) (r' : W.S j' ≤ S') (h : ∀ l, ∀ a : S, W.d j l a ∈ S) {e} (h' : CoreArithmeticNs1746 r' e) {n : ℕ}
    (n0 : n ≠ 0) (o : ω ^ n = 1) : ∃ (B : Type) (_ : CommRing B) (pr : ι → B →+* W.F) (μ : S →+* B) (μ' : S' →+* B), ∃ ρ c c' w δ,
      MatrixLinearNs1892 j j' α ω pr μ μ' ρ c c' w δ ∧ CoreArithmeticNs3620 μ μ' ρ c c' w := by
  choose δ hδ using fun l => polynomial_rings_eq_lem_6608 (W.d j l) ι
  let μ : S →+* ι → W.F := RingHom.pi fun _ => S.subtype
  let μ' : S' →+* ι → W.F := RingHom.pi fun i => (W.π (α i) : W.F →+* W.F).comp S'.subtype
  let ρ : ℚ →+* ι → W.F := RingHom.pi fun _ => Rat.castHom _
  let c : CoreArithmeticNs1920 s.N (ι → W.F) := of fun a b i => W.c j j' (α i) a b
  let c' : ι → W.F := fun i => (W.c j j' (α i)).det⁻¹
  let w : ι → W.F := fun _ => algebraMap _ _ ω
  have z : MatrixLinearNs1892 j j' α ω (Pi.evalRingHom _) μ μ' ρ c c' w δ := ⟨fun _ => funext, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i l b => hδ l b i, funext fun i => (congrArg (c' i * ·) ((Pi.evalRingHom (fun _ => W.F) i).map_det c)).trans
      (inv_mul_cancel₀ ((isUnit_iff_isUnit_det _).1 (A.hk j j' d _ (k i)).1.lie.1).ne_zero)⟩
  let 𝒯 : Set (Subring (ι → W.F)) := {T | (∀ a, μ a ∈ T) ∧ (∀ a, μ' a ∈ T) ∧ (∀ a, ρ a ∈ T) ∧ (∀ a b, c a b ∈ T) ∧ c' ∈ T ∧ w ∈ T}
  have t : sInf 𝒯 ∈ 𝒯 := ⟨fun a => Subring.mem_sInf.2 fun _ u => u.1 a, fun a => Subring.mem_sInf.2 fun _ u => u.2.1 a,
    fun a => Subring.mem_sInf.2 fun _ u => u.2.2.1 a, fun a b => Subring.mem_sInf.2 fun _ u => u.2.2.2.1 a b,
    Subring.mem_sInf.2 fun _ u => u.2.2.2.2.1, Subring.mem_sInf.2 fun _ u => u.2.2.2.2.2⟩
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706⟩ := t
  have st : ∀ l, coreArithmeticDef_94 (δ l) (sInf 𝒯) ∈ 𝒯 := fun l => by
    obtain ⟨u, v⟩ := matrix_linear_mem_lem_2070 (A.measurableDef_2 j).2.1 (A.measurableDef_2 j).2.2.1.1 (z.artinGaloisDef_16 A r r' k) (fun _ => t1 _) (fun _ => t2 _) matrix_linear_lt_lem_352 l
    have x : ∀ a, (∀ i, W.d j l (a i) = 0) → δ l a ∈ sInf 𝒯 := fun a q => (funext fun i => (hδ l a i).trans (q i) : δ l a = 0) ▸ zero_mem _
    refine ⟨fun a => ⟨t1 a, (funext (hδ l _) : δ l (μ a) = μ ⟨_, h l a⟩) ▸ t1 _⟩, fun a => ⟨t2 a, ?_⟩, fun a => ⟨matrix_linear_le_lem_2088 a, x _ fun i => ?_⟩,
      fun a b => ⟨matrix_linear_lt_lem_352 a b, v a b⟩, polynomial_rings_ne_zero_lem_118 (det_card_mem_of_submodule_matrix_lem fun a b => ⟨matrix_linear_lt_lem_352 a b, v a b⟩) matrix_linear_eq_lem_12402 z.un, matrix_linear_prop_lem_1706, x _ fun _ => polynomial_rings_eq_zero_lem_406 _ n0 ?_⟩
    · rw [h' _ μ']; exact sum_mem fun b _ => mul_mem (u b) (t2 _)
    · exact (congrArg _ (Rat.cast_def a)).trans (by simp [Derivation.leibniz_div])
    · exact (map_pow _ ω n).symm.trans (o ▸ map_one _)
  choose δ' q using fun l => artinGaloisDef_194 (δ l) _ fun a m => (sInf_le (st l) m).2
  refine ⟨(sInf 𝒯 :), _, fun i => (Pi.evalRingHom _ i).comp (sInf 𝒯).subtype, μ.codRestrict _ t1, μ'.codRestrict _ t2, ρ.codRestrict _ matrix_linear_le_lem_2088,
    of fun a b => ⟨_, matrix_linear_lt_lem_352 a b⟩, ⟨_, matrix_linear_eq_lem_12402⟩, ⟨_, matrix_linear_prop_lem_1706⟩, δ', ⟨fun _ u => Subtype.ext (funext u), fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i l b => (congrFun (q l b) i).trans (hδ l b i), Subtype.ext ((congrArg (c' * ·) ((sInf 𝒯).subtype.map_det _)).trans z.un)⟩,
    fun T a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 b => ?_⟩
  obtain ⟨b', u, v⟩ := sInf_le (show T.map (sInf 𝒯).subtype ∈ 𝒯 from ⟨fun a => ⟨_, a1 a, rfl⟩, fun a => ⟨_, a2 a, rfl⟩, fun a => ⟨_, a3 a, rfl⟩,
    fun a b => ⟨_, polynomial_rings_le_lem_1128 a b, rfl⟩, ⟨_, polynomial_rings_le_lem_1056, rfl⟩, _, polynomial_rings_exists_lem_148, rfl⟩) b.2
  exact (Subtype.ext v : b' = b) ▸ u
variable [Fact p.Prime] {v : CoreArithmeticNs226 p} (P : W.PolynomialRingsNs172 N v)
include P
theorem MatrixLinearNs1892.abs_le_of_sum_lem (z : MatrixLinearNs1892 j j' α ω pr μ μ' ρ c c' w δ) (pt : ArtinGaloisNs26) (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) (schemes_curves_eq_lem_220 : IsSchemesCurvesLePred34) (r : W.IsSumExistsPred v.V L j S) (r' : W.IsSumExistsPred v.V L j' S')
    (cp : L.Coprime p) {e o α₀} {i : ι} (k : α i ∈ ArtinGaloisNs950 v D L e o α₀) (op : W.CoreArithmeticNs112 ⊤ M (W.i j) (pr i).range) (ε : (pr i).range →+* ℂ) {x}
    (hx : ε.comp (pr i).rangeRestrict = x) (h : ∀ (a : S) (b : AlgebraicNumbers), a.1 = algebraMap _ _ b → x (μ a) = b)
    (h' : ∀ (a : S') (b : AlgebraicNumbers), a.1 = algebraMap _ _ b → x (μ' a) = b) : ∃ β ∈ ArtinGaloisNs950 v D L e o α₀, ∃ y, W.ArtinGaloisNs1088 y (x.comp μ) ∧
      W.ArtinGaloisNs1088 (mvpoly_poly_eq_lem_4 β y) (x.comp μ') ∧ W.E j' (mvpoly_poly_eq_lem_4 β y) * coeff_deg_sum_mem_lem β = c.map x * W.E j y := by
  obtain ⟨σ, y, t⟩ := (pt D C s K W _ H N A j).1 ⊤ M _ ε (r.le.trans (z.core_arithmetic_prop_lem_12 i).1) op
  have m := t.convex_measure_mem_lem_12
  have m' := core_arithmetic_mem_lem_966 k.1 m
  have t : ∀ b a, pr i b = a → W.PolynomialRingsNs1928 y a (σ.symm (x b)) := fun b a e => e ▸ hx ▸ t ((pr i).rangeRestrict b)
  have u : ∀ a : S, W.PolynomialRingsNs1928 y a (σ.symm (x (μ a))) := fun a => t _ _ (RingHom.congr_fun (z.m i) a)
  have u' : ∀ a : S', W.PolynomialRingsNs1928 (mvpoly_poly_eq_lem_4 (α i) y) a (σ.symm (x (μ' a))) := fun a => (A.pull _ _ k.1 y m _ _).1 (t _ _ (RingHom.congr_fun (z.m' i) a))
  have f : W.mvpolyPolyDef_48 S σ := fun b q => (σ.symm_apply_eq.1 ((u ⟨_, q⟩).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.polynomial_rings_iff_lem_382 m b))).symm.trans (h _ b rfl)
  have f' : W.mvpolyPolyDef_48 S' σ := fun b q => (σ.symm_apply_eq.1 ((u' ⟨_, q⟩).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.polynomial_rings_iff_lem_382 m' b))).symm.trans (h' _ b rfl)
  obtain ⟨_, _, _, k₀, c₀⟩ := (r.convex_measure_eq_lem_4656 σ).1 f
  obtain ⟨y', a, k₁, c₁⟩ := core_arithmetic_exists_lem_286 k₀ r.val_lt_lem_294.1.1 r.val_lt_lem_294.1.2 m
  obtain ⟨_, a', k₂, c₂⟩ := core_arithmetic_exists_lem_286 k₀ r.val_lt_lem_294.1.1 r.val_lt_lem_294.1.2 m'
  replace c₁ := core_arithmetic_dvd_lem_168 c₁ c₀
  replace c₂ := core_arithmetic_dvd_lem_168 c₂ c₀
  obtain ⟨v1, v2, -⟩ := polynomial_rings_eq_lem_5700 D C σ _ _ y y' a k.1 k₁
  obtain ⟨β, h_eq_hyp_3810, abs_exists_lem_148, rfl⟩ := v1 _ a' k₂
  have g : W.ArtinGaloisNs1088 y' (x.comp μ) := fun b => (congrArg _ (σ.apply_symm_apply _)).mp ((r.convex_measure_eq_lem_4656 σ).2 (.inl f) b b.2 y y' a _ k₁ c₁ (u b))
  have g' : W.ArtinGaloisNs1088 (mvpoly_poly_eq_lem_4 β y') (x.comp μ') := fun b =>
    (congrArg _ (σ.apply_symm_apply _)).mp ((r'.convex_measure_eq_lem_4656 σ).2 (.inl f') b b.2 _ _ a' _ k₂ c₂ (u' b))
  have fx := schemes_curves_eq_lem_1420 A r.le f
  obtain ⟨c₀, e, q⟩ := (A.hk j j' _ _ h_eq_hyp_3810).2 y' g.convex_measure_mem_lem_12 (r.le.trans g.le) (r'.le.trans g'.le)
  exact ⟨β, ⟨h_eq_hyp_3810, matrix_eq_lem_1332 ((v2 _ _ a' β k₂ abs_exists_lem_148).2.2.1 p _ L rfl cp r.val_lt_lem_294.1.1 c₁ c₂) k.2.1,
    fun b => P.off σ _ _ β y y' a a' fx k.1 k₁ k₂ abs_exists_lem_148 (k.2.2 b)⟩, y', g, g', q.trans (congrArg (· * _) (Matrix.ext fun b b' =>
      ((e b b').matrix_linear_eq_of_mvpoly_poly_lem_8 ((schemes_curves_eq_lem_220 D C s K W _ H N A j j' σ _ _ β y y' a a' fx k.1 k₁ k₂ abs_exists_lem_148).2.1 b b' _ (t _ _ (congrFun₂ (z.polynomial_rings_eq_of_matrix_lem_166 i) b b')))).trans
        (σ.apply_symm_apply _)))⟩
omit A P
theorem schemes_curves_eq_lem_3348 (c : CoreArithmeticNs782 p B) {n : ℤ} (h : ¬ (p : ℤ) ∣ n) {b : B} (e : (p : B) ∣ b - n) : IsUnit b := by
  obtain ⟨u, w, t⟩ := ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 h).map (Int.castRingHom B)
  obtain ⟨r, e⟩ := e
  simp only [eq_intCast, Int.cast_natCast] at t
  refine isUnit_of_mul_isUnit_right (x := w) ?_
  convert Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self (p : B))) (w * r - u) using 1
  linear_combination t + w * e
theorem prime_val_ne_zero_lem {x : ℂ} (h : x / p ∈ v.V) : v.V.valuation x < 1 := by
  rw [← mul_div_cancel₀ x (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0), map_mul]
  exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 h)).trans_lt v.lt
def towerBound (a : ComplexAnalyticNs64 v C s L) (n : ℕ) (ζ : v.V) := {o : a.R × ℕ // o.1 ^ n = 1 ∧ ∀ x y E, a.ArtinGaloisNs2186 x y E → x o.1 = ζ ^ o.2}
include A P
theorem artin_galois_eq_lem_7100 (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (sat : IsMatrixLinearEventuallyPred20) {R : Type} [CommRing R] {δ : W.ArtinGaloisNs2300 v L R} {a : ComplexAnalyticNs64 v C s L} {ι : R →+* a.R} (h : ConvexMeasureNs74 a δ ι) :
    IsDomain a.R ∧ CharZero a.R ∧ (∀ (b : 𝓞 K) (u : W.S δ.j), u.1 = W.κ b → v.V.valuation (b : K) = 1 → IsUnit (ι (δ.φ u))) ∧
    ∃ q : ℕ, q.Coprime p ∧ ∀ n (ζ : v.V), n ≠ 0 → q ∣ n → IsPrimitiveRoot ζ n → ∀ x : a.R →+* v.V, (∀ o : towerBound a n ζ, x o.1.1 = ζ ^ o.1.2) →
      ∀ (b : δ.S) (c : AlgebraicNumbers), b.1 = algebraMap _ _ c → (x (ι (δ.lam b)) : ℂ) = c := by
  obtain ⟨-, matrixLinearDef_510, norm_exists_lem_166, ⟨f, measurableDef_2, -⟩, -⟩ := (tendsto_eq_lem_400 p _ R _ P.pr.1 δ.matrixLinearDef_1292).2 a.R ι h.cp
  have := δ.matrixLinearDef_1292.2.2
  have := (RingEquiv.ofBijective _ norm_exists_lem_166).symm.toMulEquiv.isDomain _
  have polynomialRingsDef_692 := (sat D C s K W _ H N A p v P L R δ a ι h).1
  obtain ⟨x₀, y₀, E₀, h_eq_hyp_7248, -⟩ := polynomialRingsDef_692 1 fun u => one_ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 u))
  have submoduleDef_248 := (polynomialRingsDef_562 v x₀).charZero
  have ev : ∀ {x y E}, a.ArtinGaloisNs2186 x y E → ∀ b : δ.S, W.PolynomialRingsNs1928 y b (x (ι (δ.lam b))) := fun o => ((h.on _ _ _).1 o).1
  obtain ⟨q, matrix_linear_prop_of_prime_lem_26, t⟩ := core_arithmetic_eq_lem_13896 (A := v.V) h.cp.2.1 (.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 measurableDef_2).2.2)
  refine ⟨matrixLinearDef_510, submoduleDef_248, fun b u e w => ?_, q, matrix_linear_prop_of_prime_lem_26, fun n ζ n0 ⟨m, e⟩ pr x k b c u => ?_⟩
  · obtain ⟨n, g⟩ := P.pr.2.2.2 _ (b : K).2 ((v.V.valuation_le_one_iff _).1 w.le)
    refine schemes_curves_eq_lem_3348 (n := n) h.cp.2.1 (fun ⟨m, e⟩ => (prime_val_ne_zero_lem ?_).ne w) (by_contra fun c => ?_)
    · convert add_mem g (intCast_mem _ m) using 1
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      rw [e]; push_cast; field_simp; ring
    obtain ⟨x, y, E, o, c⟩ := polynomialRingsDef_692 _ c
    have r := ev o (inclusion δ.primeDef_224.le u)
    refine (prime_val_ne_zero_lem g).ne (Eq.trans (congrArg _ ?_) ((v.V.valuation_eq_one_iff _).1 c))
    rw [map_sub, map_intCast, (A.convex_measure_eventually_lem_58 r.1 b).matrix_linear_eq_of_mvpoly_poly_lem_8 (e ▸ r :)]
    rfl
  have : NeZero n := ⟨n0⟩
  have w : ∀ {x y E}, a.ArtinGaloisNs2186 x y E → (x (ι (δ.lam b)) : ℂ) = c := fun o => (ev o b).matrix_linear_eq_of_mvpoly_poly_lem_8 (u ▸ A.polynomial_rings_iff_lem_382 (ev o b).1 c)
  refine (congrArg _ (t {x | ∃ y E, a.ArtinGaloisNs2186 x y E} x₀ x (fun _ => witt_subspace_eq_zero_lem_8 P.pr.2.2.1.toIsHausdorff)
    (.of_ne_zero fun z => Nat.cast_ne_zero.2 P.pr.1.ne_zero (congrArg Subtype.val z : (p : ℂ) = 0)) (fun τ g r => ?_) _ ?_
    fun _ ⟨_, _, o⟩ => Subtype.ext ((w o).trans (w h_eq_hyp_7248).symm))).trans (w h_eq_hyp_7248)
  · have g : τ ^ n = 1 := by rw [e, pow_mul, g, one_pow]
    obtain ⟨i, -, z⟩ := pr.eq_pow_of_pow_eq_one (ξ := x₀ τ) (by rw [← map_pow, g, map_one])
    exact (k ⟨(τ, i), g, fun x y E o => (r x ⟨y, E, o⟩).trans z.symm⟩).trans z
  exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom Subtype.val_injective).1 (u ▸ ((IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicNumbers).2
    (Algebra.IsAlgebraic.isAlgebraic c)).algHom (algebraMap AlgebraicNumbers W.F).toIntAlgHom :)).algHom (ι.comp δ.lam).toIntAlgHom

end PureShimura.PolynomialRingsNs526.CoreArithmeticNs1658
