import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurvesExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.SchemesCurvesNs650
open Matrix PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530
open MatrixLinearNs2048 (MatrixLinearNs1610 ArtinGaloisNs1534 MatrixLinearNs62 ArtinGaloisNs2926 CoreArithmeticNs1252 cont_eq_lem_14 convexMeasureDef_422 artin_galois_le_lem_2234 IsConvexMeasureExistsPred152)
section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {N n : ℕ} (ψ : B →+* B')
theorem matrix_sum_eq_lem_194 {ι : Type} [Fintype ι] (x : ι → B) (c : ι → CoreArithmeticNs1920 N B) : (∑ i, x i • c i).map ψ = ∑ i, ψ (x i) • (c i).map ψ := by
  ext a b; simp [Matrix.sum_apply]
theorem matrix_sum_eq_lem_132 (L : MatrixMatrixSumStruct N) (x : IsPolynomialRingsEqPred490 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext a b; simp [ad, Matrix.sum_apply]
theorem sum_eq_lem_322 (g : CoreArithmeticNs1920 N B) (x : IsPolynomialRingsEqPred490 N B) : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := funext fun i => ψ.map_mulVec g x i
theorem sum_eq_lem_148 {ι : Type} [Fintype ι] (c : Fin N → CoreArithmeticNs1920 N B) (z : ι → B) (x : ι → IsPolynomialRingsEqPred490 N B) :
    cont_eq_lem_14 c (∑ j, z j • x j) = ∑ j, z j • cont_eq_lem_14 c (x j) := by
  simp only [cont_eq_lem_14, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum, smul_assoc]
  exact Finset.sum_comm
theorem linear_recurrence_eq_lem_36 {c c' : Fin N → CoreArithmeticNs1920 N B} {g : CoreArithmeticNs1920 N B} (h : ∀ x, g * cont_eq_lem_14 c x = cont_eq_lem_14 c' (g *ᵥ x) * g) (x : IsPolynomialRingsEqPred490 N B') :
    g.map ψ * cont_eq_lem_14 (fun i => (c i).map ψ) x = cont_eq_lem_14 (fun i => (c' i).map ψ) (g.map ψ *ᵥ x) * g.map ψ := by
  rw [show x = ∑ j, x j • ψ ∘ Pi.single j 1 by ext i; simp [Pi.single_apply, apply_ite ψ], mulVec_sum]
  simp only [mulVec_smul, sum_eq_lem_148, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← sum_eq_lem_322]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (·.map ψ) (h (Pi.single j 1))
  simp only [Matrix.map_mul, cont_eq_lem_14, matrix_sum_eq_lem_194] at this
  exact this
theorem coreArithmeticDef_106 (d : Derivation ℤ B' B') : MatrixLinearNs380 ψ (d.toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) := fun a b =>
  (congrArg d (map_mul ψ a b)).trans ((d.leibniz _ _).trans (congrArg _ (mul_comm _ _)))
theorem polynomial_rings_mem_lem_68 [IsDomain B] [CharZero B] (d : Derivation ℤ B B) {r : B} (h : IsAlgebraic ℤ r) : d r = 0 := by
  obtain ⟨f, z, e⟩ := h
  induction k : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ m ih =>
  have o : f.natDegree ≠ 0 := fun o => z (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero o] at e ⊢
    rw [show f.coeff 0 = 0 by simpa using e, map_zero])
  have := d.comp_aeval_eq r f
  rw [e, map_zero, smul_eq_mul, zero_eq_mul] at this
  exact this.elim (fun w => ih _ (k ▸ Polynomial.natDegree_derivative_lt o) _
    (mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero o) w rfl) id
variable {s : WittSubspaceNs8} {P : MatrixLinearNs1610 A s.N n} {φ : A →+* B} {g : CoreArithmeticNs1920 s.N B}
include ψ in
theorem matrix_det_eq_lem_296 (h : CoreArithmeticNs1252 s B) : CoreArithmeticNs1252 s B' := ⟨map_ofNat ψ 2 ▸ h.1.map ψ, by
  rw [show matrix_linear_mem_lem_2370 s.L B' = ψ.mapMatrix (matrix_linear_mem_lem_2370 s.L B) from Matrix.ext fun _ _ => (map_intCast ψ _).symm, ← RingHom.map_det]
  exact h.2.map ψ⟩
theorem matrix_eq_lem_2716 (h : ArtinGaloisNs1534 P φ g) : ArtinGaloisNs1534 P (ψ.comp φ) (g.map ψ) := by
  refine ⟨h.1.map ψ.mapMatrix, fun x => (linear_recurrence_eq_lem_36 ψ h.2.1 x).trans (congrArg (fun c => cont_eq_lem_14 c _ * _) (funext fun i =>
    Matrix.ext fun _ _ => map_intCast ψ _)), ?_⟩
  have := congrArg (·.map ψ) h.2.2
  simp only [Matrix.map_mul, MatrixLinearNs1610.ad, cont_eq_lem_14, matrix_sum_eq_lem_194, convexMeasureDef_422, diagonal_map (map_zero ψ), map_sub, map_natCast, map_one] at this
  exact this
theorem core_arithmetic_exists_lem_2 {𝒬} (h : MatrixLinearNs62 P 𝒬 φ g) : MatrixLinearNs62 P 𝒬 (ψ.comp φ) (g.map ψ) := ⟨matrix_eq_lem_2716 ψ h.1, fun Q m => by
  rw [← MvPolynomial.map_map, ← h.2 Q m, artin_galois_le_lem_2234, artin_galois_le_lem_2234, MvPolynomial.eval₂_comp_left]
  exact congrArg₂ (MvPolynomial.eval₂ · · Q) (RingHom.ext_int _ _) (funext fun i => by simp [mulVec, dotProduct])⟩
theorem computable_eq_lem_48 (de : IsAnalyticDerivExistsPred) (e : MatrixLinearNs2828 P.t) (o : P.ConvexMeasureSitesNs2) (d : Derivation ℤ B B) : P.LinearRecurrenceNatNs8 φ d :=
  ((de _ _ _ e).2 P.d fun i j => (o.dt i j).1).2 _ φ _ (coreArithmeticDef_106 φ d)
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {l N p M : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {v : CoreArithmeticNs226 p} {R : Type} [CommRing R]
  (δ : W.ArtinGaloisNs2300 v M R)
structure ComplexAnalyticNs18 (d : Fin s.m → Derivation ℤ R R) (a : Fin s.m → IsPolynomialRingsEqPred490 s.N R) : Prop where
  du : LinearRecurrenceNs14 d (δ.φ ∘ (W.P δ.j).t) ∧ ∀ i j r, d i (d j r) = d j (d i r)
  ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, MatrixLinearNs380 ψ e → (∀ r, e r = ∑ j, e (δ.φ ((W.P δ.j).t j)) * ψ (d j r)) ∧
    δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) • ((W.P δ.j).Γ j).map (ψ.comp δ.φ) =
      ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ
  cn : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e b, ArtinGaloisNs2926 (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e b ↔
    b = ∑ j, e (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j
theorem ArtinGaloisStruct12 (de : IsAnalyticDerivExistsPred) (co : IsConvexMeasureExistsPred152) (A : W.SchemesCurvesNs726 H N) : ∃ d a, ComplexAnalyticNs18 δ d a := by
  obtain ⟨e, o, u, -⟩ := A.measurableDef_2 δ.j
  obtain ⟨⟨d, h⟩, k⟩ := de _ _ _ δ.matrixLinearDef_1292.1
  choose a ha _ using fun j => (co s _ _ _ δ.φ o (matrix_det_eq_lem_296 δ.φ u) _ δ.iso.1).1 (d j) (computable_eq_lem_48 de e o (d j))
  have ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, MatrixLinearNs380 ψ e → δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) •
      ((W.P δ.j).Γ j).map (ψ.comp δ.φ) = ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ := fun ψ e b => by
    rw [show δ.g.map e = ∑ j, e (δ.φ ((W.P δ.j).t j)) • (δ.g.map (d j)).map ψ from Matrix.ext fun x y =>
      ((Matrix.sum_apply _ _ _ _).trans ((k d h).2 _ ψ e b _).symm).symm]
    refine Eq.trans ?_ (congrArg (· * δ.g.map ψ) (sum_eq_lem_148 (fun i => (s.L.c i).map Int.cast) _ fun j => ψ ∘ a j).symm)
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map ψ) (ha j).2
    simp only [MatrixLinearNs1610.convex_measure_le_lem_46, show ∀ i, d j (δ.φ _) = _ from h j, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Matrix.map_mul, Matrix.map_add _ (map_add ψ), matrix_sum_eq_lem_132] at this
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  exact ⟨d, a, ⟨h, (k d h).1⟩, fun ψ e b => ⟨(k d h).2 _ ψ e b, ch ψ e b⟩, fun ψ e' b =>
    have c : ArtinGaloisNs2926 (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e' (∑ j, e' (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j) := ⟨computable_eq_lem_48 de e o e', ch ψ _ (coreArithmeticDef_106 ψ e')⟩
    ⟨fun w => ((co s _ _ _ (ψ.comp δ.φ) o (matrix_det_eq_lem_296 (ψ.comp δ.φ) u) _ (matrix_eq_lem_2716 ψ δ.iso.1)).1 e' c.1).unique w c, fun w => w ▸ c⟩⟩
variable {δ} {d : Fin s.m → Derivation ℤ R R} {a₀ : Fin s.m → IsPolynomialRingsEqPred490 s.N R}
theorem ComplexAnalyticNs18.convex_measure_prop_lem_1812 [Fact p.Prime] (b : ComplexAnalyticNs18 δ d a₀) {a : ComplexAnalyticNs64 v C s M} {ι : R →+* a.R} (h : ConvexMeasureNs74 a δ ι) (i : Fin s.m) :
    a.A i = ι ∘ a₀ i ∧ ∀ r, a.d i (ι r) = ι (d i r) := by
  have e : ∀ j, a.d i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun j => (h.t j).1 ▸ a.dt i j
  exact ⟨((b.cn ι _ _).1 (h.t i).2).trans (by simp only [e]; simp), fun r => ((b.ch ι _ (coreArithmeticDef_106 ι (a.d i))).1 r).trans
    ((Finset.sum_congr rfl fun j _ => congrArg (· * _) (e j)).trans (by simp))⟩
theorem ArtinGaloisNs2300.measurableDef_2 (complexAnalyticDef_58 : IsMatrixIffPred16) (A : W.SchemesCurvesNs726 H N) (δ : W.ArtinGaloisNs2300 v M R) : δ.φ.Etale ∧ δ.lam.Etale ∧
    MatrixLinearNs2828 (Subring.inclusion δ.primeDef_224.le ∘ (W.P δ.j).t) :=
  have k := (complexAnalyticDef_58 _ _ _ (A.measurableDef_2 δ.j).1).2.2.2.1
  have e := (k _ _).1.2 δ.primeDef_224.measurableDef_2
  ⟨(k _ _).1.1 δ.matrixLinearDef_1292.1, ((complexAnalyticDef_58 _ _ _ e).2.2.2.1 _ _).1.1 δ.matrixLinearDef_1292.1, e⟩

end PureShimura.PolynomialRingsNs526.SchemesCurvesNs650
