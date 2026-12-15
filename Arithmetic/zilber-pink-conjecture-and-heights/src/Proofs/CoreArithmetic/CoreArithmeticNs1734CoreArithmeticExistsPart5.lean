import Proofs.MatrixLinear.CoreArithmeticNs1734MatrixEq2252
import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearNs2206

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
section
variable {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l}
theorem core_arithmetic_exists_lem_1322 (σ : MatrixLinearNs1452.Std H) (F : Type) [Field F] [CharZero F] : MatrixLinearNs1452.ArtinGaloisNs636 H F :=
  σ.tac_step_4 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
theorem polynomial_rings_mem_lem_516 (σ : MatrixLinearNs1452.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : CoreArithmeticNs1920 n F} (h : g ∈ MatrixLinearNs1452.G H Λ A) :
    g⁻¹ ∈ MatrixLinearNs1452.G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := by
  obtain ⟨g', a, b, c⟩ := (core_arithmetic_exists_lem_1322 σ F).matrix_linear_exists_lem_162 h
  rw [inv_eq_right_inv b]
  exact ⟨a, b, c⟩
theorem core_arithmetic_mem_lem_442 {R R' : Type} [CommRing R] [CommRing R'] (h2 : IsUnit (2 : R)) (φ : R →+* R') {A : Subring R} {A' : Subring R'}
    (hA : ∀ a ∈ A, φ a ∈ A') {g : CoreArithmeticNs1920 n R} (h : g ∈ MatrixLinearNs1452.G H Λ A) : g.map φ ∈ MatrixLinearNs1452.G H Λ A' :=
  (sup_le (MatrixLinearNs1452.polynomial_rings_le_lem_1844 fun ν u a b => Submonoid.mem_comap.2 ((MatrixLinearNs1452.convex_measure_eq_of_matrix_lem_154 φ ν u).symm ▸ MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 ν (hA _ a) (hA _ b))))
    (MatrixLinearNs1452.core_arithmetic_le_lem_1444 fun i a b x c => Submonoid.mem_comap.2 ((MatrixLinearNs1452.matrix_eq_lem_446 φ h2 i x).symm ▸ MatrixLinearNs1452.matrix_linear_le_lem_2054 a b (hA _ c))) :
      MatrixLinearNs1452.G H Λ A ≤ (MatrixLinearNs1452.G H Λ A').comap φ.mapMatrix) h
end
section
variable {p n : ℕ} (e : Loc p)
def Loc.I (g : CoreArithmeticNs1920 n e.K) : Prop := ∀ i j, g i j ∈ e.W
def Loc.S (g : CoreArithmeticNs1920 n e.K) : Prop := ∀ i j, e.v.ν (g i j).1 < 1
variable {e} {g g' : CoreArithmeticNs1920 n e.K}
theorem Loc.I.mul (h : e.I g) (h' : e.I g') : e.I (g * g') := fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem Loc.I.pow (h : e.I g) (k : ℕ) : e.I (g ^ k) := by
  induction k with
  | zero => exact fun i j => by rw [pow_zero, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  | succ k ih => exact pow_succ g k ▸ ih.mul h
theorem Loc.S.i (h : e.S g) : e.I g := fun i j => (e.matrixDetDef_36 _).2 (h i j).le
theorem Loc.S.mul (h : e.I g) (h' : e.S g') : e.S (g * g') := fun i j => e.core_arithmetic_le_lem_36.1 (by
  rw [Matrix.mul_apply, AddSubmonoidClass.coe_finset_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => e.core_arithmetic_le_lem_36.2 ?_
  rw [Subfield.coe_mul, map_mul]
  exact (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.matrixDetDef_36 _).1 (h i k))).trans_lt (h' k j))
theorem Loc.nu_2 (e : Loc p) {m : ℕ} (h : m.Coprime p) : e.v.ν m = 1 := by
  obtain ⟨_, j, hj⟩ := e.cp
  rw [hj, map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 h.symm]
theorem Loc.IsCoreArithmeticEqPred2 (e : Loc p) (h : 2 < p) : IsUnit (2 : e.W.toSubring) := by
  have : e.v.ν 2 = 1 := by exact_mod_cast e.nu_2 ((Nat.coprime_primes Nat.prime_two e.v.hp.1).2 h.ne)
  exact IsUnit.of_mul_eq_one ⟨2⁻¹, (e.matrixDetDef_36 _).2 (show e.v.ν 2⁻¹ ≤ 1 by rw [map_inv₀, this, inv_one])⟩
    (Subtype.ext (mul_inv_cancel₀ two_ne_zero))
theorem Loc.IsSubmoduleIffPred (e : Loc p) (n : ℕ) : ∃ f : CoreArithmeticNs1920 n e.K → Fin n × Fin n → Fin p, ∀ g g', e.I g → e.I g' → g.map e.σ = g →
    g'.map e.σ = g' → f g = f g' → e.S (g - g') := by
  haveI := Fact.mk e.v.hp.1
  have : ∀ a : e.K, ∃ r : Fin p, a ∈ e.W → e.σ a = a → e.w.V.valuation (a - (r : ℕ)) < 1 := fun a => by
    by_cases h : a ∈ e.W ∧ e.σ a = a
    · let π := IsLocalRing.residue e.w.V
      have z : ∀ x, π x = 0 ↔ e.w.V.valuation x < 1 := fun x =>
        (IsLocalRing.residue_eq_zero_iff x).trans (e.w.V.valuation_lt_one_iff x)
      haveI : CharP (IsLocalRing.ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero e.v.hp.1).2
        ((map_natCast π p).symm.trans ((z p).2 e.w.lt))
      have h1 : π ⟨a, h.1⟩ ^ p = π ⟨a, h.1⟩ := by
        rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, z]
        have := (e.v.fr a).2 ((e.matrixDetDef_36 _).1 h.1)
        rw [← e.hK.1, h.2] at this
        exact e.core_arithmetic_le_lem_36.2 this
      obtain ⟨r, hr⟩ : π ⟨a, h.1⟩ ∈ (ZMod.castHom dvd_rfl (IsLocalRing.ResidueField e.w.V)).fieldRange :=
        (bot_le : (⊥ : Subfield _) ≤ _) ((Subfield.mem_bot_iff_pow_eq_self _ p).2 h1)
      refine ⟨⟨r.val, r.val_lt⟩, fun _ _ => (z (⟨a, h.1⟩ - r.val)).1 ?_⟩
      rw [map_sub, map_natCast, ← hr, ZMod.castHom_apply, ZMod.natCast_val, sub_self]
    · exact ⟨⟨0, e.v.hp.1.pos⟩, fun a b => (h ⟨a, b⟩).elim⟩
  choose r hr using this
  refine ⟨fun g i => r (g i.1 i.2), fun g g' a a' b b' c i j => e.core_arithmetic_le_lem_36.1 ?_⟩
  have h1 := hr _ (a i j) (congrFun (congrFun b i) j)
  rw [show r (g i j) = r (g' i j) from congrFun c (i, j)] at h1
  simpa using Valuation.map_sub_lt _ h1 (hr _ (a' i j) (congrFun (congrFun b' i) j))
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P : ArtinGaloisNs1088 e}
theorem core_arithmetic_eq_lem_19172 (η η') : (P.core_arithmetic_eq_lem_134 η).core_arithmetic_eq_lem_134 η' = P.core_arithmetic_eq_lem_134 (η * η') := congrArg (ArtinGaloisNs1088.mk P.y · P.E) (Matrix.mul_assoc _ _ _)
theorem core_arithmetic_eq_lem_14808 : P.core_arithmetic_eq_lem_134 1 = P := congrArg (ArtinGaloisNs1088.mk P.y · P.E) (Matrix.mul_one _)
theorem matrix_eq_lem_2874 (g g') : (P.matrix_linear_exists_lem g').matrix_linear_exists_lem g = P.matrix_linear_exists_lem (g * g') := congrArg (ArtinGaloisNs1088.mk P.y P.a) (by
  rw [Matrix.map_mul, Matrix.mul_assoc]; rfl)
theorem matrix_eq_lem_2520 : P.matrix_linear_exists_lem 1 = P := congrArg (ArtinGaloisNs1088.mk P.y P.a) (by rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul])
theorem ArtinGaloisNs1958.card_eq_lem_12 (core_arithmetic_le_lem_4224 : E.ArtinGaloisNs452 D) {c x h} (a : ArtinGaloisNs1958 P c x h) (u : IsUnit h) {α : CoreArithmeticNs1920 D.n ℚ} (k : P.E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = P.E) : α = 1 := by
  obtain ⟨-, -, Q, ⟨d, -, β, ⟨-, -, β', -, e1, -⟩, -, -, matrix_linear_eq_lem_9940⟩, -, E₀, on, matrix_linear_eq_lem_662⟩ := a
  have h1 : E₀ * CoreArithmeticNs3762.coeff_deg_sum_mem_lem (β * α - β) = 0 := by
    rw [← Matrix.one_mul E₀, ← nonsing_inv_mul h ((isUnit_iff_isUnit_det _).1 u), Matrix.mul_assoc _ h, ← matrix_linear_eq_lem_662, Matrix.mul_assoc,
      show CoreArithmeticNs3762.coeff_deg_sum_mem_lem (β * α - β) = CoreArithmeticNs3762.coeff_deg_sum_mem_lem (β * α) - CoreArithmeticNs3762.coeff_deg_sum_mem_lem β from map_sub (Rat.castHom ℂ).mapMatrix _ _, matrix_eq_lem_2252, Matrix.mul_sub,
      ← Matrix.mul_assoc Q.E, matrix_linear_eq_lem_9940, k, sub_self, Matrix.mul_zero]
  have h2 : β * α - β = 0 := Matrix.ext fun i j => congrFun (core_arithmetic_le_lem_4224 (fun i => (β * α - β) i j) fun y hy => funext fun k => by
    have := congrFun (((c.fr _ _ _ on).2.1.2.2.1 fun i => CoreArithmeticNs3762.coeff_deg_sum_mem_lem (β * α - β) i j).1 (funext fun i => congrFun (congrFun h1 i) j) y hy) k
    refine Complex.ofReal_injective (Eq.trans ?_ this)
    simp [artinGaloisDef_152, ad, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, mulVec, dotProduct, Matrix.sum_apply]) i
  rw [← Matrix.one_mul α, ← e1, Matrix.mul_assoc, sub_eq_zero.1 h2]

omit [Fact p.Prime] in
theorem linear_recurrence_le_lem (grp : IsMatrixLinearExistsPred648) (red : IsArtinGaloisExistsPred504) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred52) (core_arithmetic_eq_lem_4600 : IsCoreArithmeticExistsPred470) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) : MvpolyPolyAnalyticStruct4 := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, red⟩ := red D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, core_arithmetic_eq_lem_1400⟩ := core_arithmetic_eq_lem_1400 D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, core_arithmetic_eq_lem_4600⟩ := core_arithmetic_eq_lem_4600 D C g IsCoreArithmeticExistsPred526
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + g.s.N * g.s.N + 2, by omega, fun p _ e eg hc P b γ ⟨_, ⟨h, hW, hu, _, m0⟩, _, h_zmod_eq_hyp_30, val_lt_lem_128, _⟩ => ?_⟩
  have gi := ((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := red p e eg (by omega)
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := core_arithmetic_eq_lem_1400 p e eg (by omega)
  replace core_arithmetic_eq_lem_4600 := core_arithmetic_eq_lem_4600 p e eg (by omega) 1
  subst eg
  rw [pow_one, pow_one] at core_arithmetic_eq_lem_4600
  have σ := e.hH.1
  have core_arithmetic_iff_lem_206 : ∀ a ∈ e.IsAbsExistsPred234, a * a⁻¹ = 1 := fun a h => mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 (gi a h).1)
  have ex : ∀ η ∈ e.IsAbsExistsPred234, PolynomialRingsNs6 (P.core_arithmetic_eq_lem_134 η) P → ∃! j, j ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ ∧ ArtinGaloisNs2082 (P.core_arithmetic_eq_lem_134 η) (P.matrix_linear_exists_lem j) := fun η a r =>
    let ⟨_, m, _⟩ := (polynomial_rings_not_lem_24 _ _ _ m0).2.2.1 η a
    ((polynomial_rings_not_lem_24 _ _ _ m).2.2.2.2.1 _ _ _ m0).2 r
  have mu : ∀ {η j η' j'}, AbelianHeightsNs16 P η j → AbelianHeightsNs16 P η' j' → AbelianHeightsNs16 P (η * η') (j * j') := fun a a' => ⟨(gi _ a.1).2.2 _ a'.1,
    mul_mem a.2.1 a'.2.1, core_arithmetic_eq_lem_19172 (P := P) _ _ ▸ matrix_eq_lem_2874 (P := P) _ _ ▸
      (n1 _ _ ((n1 _ _ a.2.2).2.2.1 _ a'.1)).2.1 _ (.inl ((n1 _ _ a'.2.2).2.2.2.1 _))⟩
  have un : ∀ {η j j'}, AbelianHeightsNs16 P η j → AbelianHeightsNs16 P η j' → j = j' := fun a a' => (ex _ a.1 (a.2.2.1.matrixDef_10 P.E)).unique a.2 a'.2
  refine ⟨?_, fun η j s => ⟨fun η' j' s' => ⟨mu s s', fun k => un s (k ▸ s'), fun k => ?_⟩, fun k => ?_⟩,
    fun η a r => (ex η a ((r2 _ _).2 r).1).exists.imp fun _ h => ⟨a, h⟩⟩
  · obtain ⟨_, _, _, _, -, a, -, y', u, u', E, m, l, q⟩ := val_lt_lem_128
    exact ⟨h_zmod_eq_hyp_30.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 (r1 _ a.2.1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  · subst k
    have h1 := (n1 _ _ ((n1 _ _ s.2.2).2.1 _ (.inl (n1 _ _ s'.2.2).1))).2.2.1 _ (gi _ s'.1).2.1
    rw [core_arithmetic_eq_lem_19172, core_arithmetic_eq_lem_19172, core_arithmetic_iff_lem_206 _ s'.1, core_arithmetic_eq_lem_14808] at h1
    obtain ⟨-, c, x, a, -⟩ := m0
    have u : IsUnit (h.map e.K.subtype) := hu.map e.K.subtype.mapMatrix
    have m := (gi _ s.1).2.2 _ (gi _ s'.1).2.1
    obtain ⟨c', x', h', a'⟩ := (matrix_linear_le_lem_238 _ _ _ _ a).1 _ m
    obtain ⟨k, -, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (matrix_linear_le_lem_238 _ _ _ _ a).2.2.2.2 _ m _ _ _ a'
    have u' : IsUnit h' := isUnit_of_mul_isUnit_left (linear_recurrence_eq_lem_500 ▸ u)
    obtain ⟨_, -, α, -, -, e1, e2⟩ := (n1 _ _ h1).2.2.2.2 _ _ _ _ _ _ a' a u' (by
      rwa [linear_recurrence_eq_lem_500, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u'), Matrix.one_mul])
    rw [a.card_eq_lem_12 (artin_galois_exists_lem_806 D _ IsCoreArithmeticExistsPred526 e.matrix_linear_mem_of_mvpoly_poly_lem_134).1 u e2, convex_measure_eq_lem_3208, Matrix.one_mul, show (P.core_arithmetic_eq_lem_134 _).a = P.a * _ from rfl, ‹P.a = 1›,
      Matrix.one_mul] at e1
    rw [← Matrix.one_mul η', e1, Matrix.mul_assoc, mul_eq_one_comm.1 (core_arithmetic_iff_lem_206 _ s'.1), Matrix.mul_one]
  · have hγ := matrix_mem_lem_252 (e := e) h_zmod_eq_hyp_30
    obtain ⟨h', m, k₁, b₁, rfl⟩ := (polynomial_rings_not_lem_24 _ _ _ m0).2.2.1 η s.1
    obtain ⟨e1, k₂, b₂, e2⟩ := ((polynomial_rings_not_lem_24 _ _ _ m).2.2.2.2.1 _ _ _ ((polynomial_rings_not_lem_24 _ _ _ m0).2.2.2.1 j s.2.1)).1 s.2.2
    have injDef_42 : j ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring := by
      rw [← Matrix.mul_one j, ← (polynomial_rings_mem_lem_516 σ hW).2.1, ← Matrix.mul_assoc, e2]
      exact mul_mem (mul_mem (mul_mem hW b₁) b₂) (polynomial_rings_mem_lem_516 σ hW).1
    have h_step_hyp_16934 : j.map e.σ = j := by
      have h1 := ((((core_arithmetic_eq_lem_4600 _).2 _ (((core_arithmetic_eq_lem_4600 P).2 _ val_lt_lem_128).2.1 η s.1)).1 _ _ (((core_arithmetic_eq_lem_4600 P).2 _ val_lt_lem_128).2.2.1 j)).2.2 s.2.2)
      have h2 := (n1 _ _ h1).2.2.1 _ (gi _ hγ).2.1
      rw [core_arithmetic_eq_lem_19172, core_arithmetic_eq_lem_19172, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc, core_arithmetic_iff_lem_206 _ hγ, Matrix.mul_one,
        show ((P.core_arithmetic_eq_lem_134 γ).matrix_linear_exists_lem _).core_arithmetic_eq_lem_134 γ⁻¹ = ((P.core_arithmetic_eq_lem_134 γ).core_arithmetic_eq_lem_134 γ⁻¹).matrix_linear_exists_lem _ from rfl, core_arithmetic_eq_lem_19172, core_arithmetic_iff_lem_206 _ hγ, core_arithmetic_eq_lem_14808] at h2
      exact un ⟨s.1, core_arithmetic_mem_lem_442 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) s.2.1, h2⟩ s
    have tensorPower : ∀ m : ℕ, AbelianHeightsNs16 P (η ^ (m + 1)) (j ^ (m + 1)) := fun m => by
      induction m with
      | zero => rwa [zero_add, pow_one, pow_one]
      | succ m ih => rw [pow_succ, pow_succ j]; exact mu ih s
    have I : ∀ g ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, e.I g := fun g h => MatrixLinearNs1452.matrix_linear_mem_lem_2114 (e.IsCoreArithmeticEqPred2 (by omega)) h
    obtain ⟨f, hf⟩ := e.IsSubmoduleIffPred e.s.N
    obtain ⟨i, i', ne, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (p ^ (e.s.N * e.s.N) + 1) => f (j ^ i.1)) (by simp)
    wlog lt : i'.1 < i.1 generalizing i i'
    · exact this i' i ne.symm hi.symm (by have := Fin.val_ne_of_ne ne; omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt lt
    have h_step_hyp_21232 : ∀ m : ℕ, (j ^ m).map e.σ = j ^ m := fun m => (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) h_step_hyp_16934)
    have h3 := Loc.S.mul (I _ (polynomial_rings_mem_lem_516 σ (pow_mem injDef_42 i'.1)).1) (hf _ _ ((I j injDef_42).pow _) ((I j injDef_42).pow _) (h_step_hyp_21232 _) (h_step_hyp_21232 _) hi)
    rw [hm, add_assoc, pow_add, Matrix.mul_sub, ← Matrix.mul_assoc, (polynomial_rings_mem_lem_516 σ (pow_mem injDef_42 i'.1)).2.2, Matrix.one_mul] at h3
    refine ⟨injDef_42, h_step_hyp_16934, ?_, m + 1, m.succ_pos, le_trans (show m + 1 ≤ p ^ (e.s.N * e.s.N) by have := i.2; omega) (Nat.pow_le_pow_right (by omega)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2))), tensorPower m, Commute.pow_left k _, fun a a' => ?_⟩
    · rw [h_step_hyp_16934] at e1
      exact ((congrArg (· * j) e1).trans (by rw [Matrix.mul_assoc, (polynomial_rings_mem_lem_516 σ injDef_42).2.2, Matrix.mul_one])).symm
    · rw [← pow_sub_one_mul a.pos.ne']
      exact Loc.S.mul (h3.i.pow _) h3 a a'

end PureShimura.CoreArithmeticNs1734
