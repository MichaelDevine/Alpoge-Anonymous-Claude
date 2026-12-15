import Proofs.AbelianHeights.RelativeFormConvexMeasureNs1172
import Proofs.CoreArithmetic.AbelianHeightsNs4CoreArithmeticEqPart4

namespace CoreArithmeticNs2522.RelativeForm

open CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 PolynomialRingsNs1366 AbelianHeightsNs4 AbelianHeightsNs4.CoreArithmeticNs2288

namespace ArtinGaloisNs2724

section
open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T Module
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem sum_exists_lem_352 {L : AddSubgroup (PolynomialRingsStruct384 n)} (h : L ≤ PolynomialRingsNs410.MatrixLinearNs2444 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n, m • a ∈ L) : ∃ T l, CoreArithmeticNs1934 L T l ∧
      (∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, ∑ j, c j • matrix_linear_iff_of_submodule_lem_24 j (T a) ∈ L) ∧
      ∀ (j : Fin 8) (x : PolynomialRingsStruct384 n), T.symm (inj (m := fun _ : Fin 8 => n) j x) ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → x ∈ L := by
  classical
  obtain ⟨A, s, a₁, a₂, e⟩ := matrix_exists_lem_250 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : PolynomialRingsStruct384 (CoreArithmeticNs2670 n) →ₗ[ℚ] Fin 4 → PolynomialRingsStruct384 n := LinearMap.pi fun i => matrix_linear_iff_of_submodule_lem_24 (σ (.inl i))
  let q : PolynomialRingsStruct384 (CoreArithmeticNs2670 n) →ₗ[ℚ] Fin 4 → PolynomialRingsStruct384 n := LinearMap.pi fun i => matrix_linear_iff_of_submodule_lem_24 (σ (.inr i))
  have all : ∀ {P : PolynomialRingsStruct384 n → Prop} {a : PolynomialRingsStruct384 (CoreArithmeticNs2670 n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (matrix_linear_iff_of_submodule_lem_24 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have mvpoly_poly_ideal_mem_lem_34 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨core_arithmetic_exists_of_log_surj_lem fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, IsMatrixSumEqPred2 a b = matrixSumDef_38 (p a) (p b) + matrixSumDef_38 (q a) (q b) := fun a b => by
    rw [sum_iff_lem_24, ← σ.sum_comp, Fintype.sum_sum_type, sum_eq_lem_1246, sum_eq_lem_1246]
    rfl
  let r := q - sumMatrixDef_8 A ∘ₗ p
  let L' : AddSubgroup (PolynomialRingsStruct384 (CoreArithmeticNs2670 n)) :=
    { carrier := {a | (∀ i, p a i ∈ coreArithmeticDef_1548 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ coreArithmeticDef_1548 L := fun a p b q => sum_eq_zero_lem_48 (h p) (h q)
  have low : ∀ a, (∀ i, matrix_linear_iff_of_submodule_lem_24 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (core_arithmetic_mem_of_matrix_lem_56 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • matrix_linear_iff_of_submodule_lem_24 i a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n := fun a x =>
    all (P := fun y => m • y ∈ PolynomialRingsNs410.MatrixLinearNs2444 n) (fun i => core_arithmetic_mem_lem_476 k (x.1 i)) fun i => core_arithmetic_mem_lem_476 k (by
      have := add_mem (le (x.2 i)) (core_arithmetic_mem_of_matrix_lem_56 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : MatrixLinearNs1312 (M := ⊥) 1 m L' := ⟨m0, fun a => (core_arithmetic_mem_of_matrix_lem_48 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => core_arithmetic_iff_lem_370.2 fun i => map_nsmul (matrix_linear_iff_of_submodule_lem_24 i) m a ▸ up a x i, fun g a a' x y => by
      have := core_arithmetic_iff_lem_370.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (matrix_linear_iff_of_submodule_lem_24 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : AlgClosureLoc10) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ AlgebraicNumbers)) }
  obtain ⟨T, t₁, t₂⟩ := st.MatrixLinearStruct10
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (matrix_linear_iff_of_submodule_lem_24 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    ⟨σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩,
    fun j x hx => ?_⟩
  rotate_left
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - sumMatrixDef_8 A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, sum_eq_of_matrix_lem_318]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  · have hL' : inj (m := fun _ : Fin 8 => n) j x ∈ L' := by
      simpa only [T.apply_symm_apply] using (t₂ _).2 hx
    obtain ⟨i | i, rfl⟩ := σ.surjective j
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = Pi.single i x := by
        funext i'
        simp [p, core_arithmetic_eq_lem_18462, Pi.single_apply]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = 0 := by
        funext i'
        simp [q, core_arithmetic_eq_lem_18462]
      have hx : x ∈ coreArithmeticDef_1548 L := by simpa [hp] using hL'.1 i
      have hA (i') : A i' i • x ∈ L := by
        have := hL'.2 i'
        simp only [r, LinearMap.sub_apply, LinearMap.comp_apply, hp, hq] at this
        rw [Pi.sub_apply, sum_eq_of_matrix_lem_318] at this
        simpa [Pi.single_apply, -zsmul_eq_mul] using this
      have hs : s • x ∈ L := by
        have hs : s = ∑ i', A i' i * A i' i := by
          simpa [Matrix.mul_apply] using (congrFun (congrFun a₂ i) i).symm
        rw [hs, Finset.sum_smul]
        exact sum_mem fun i' _ => by rw [mul_smul]; exact zsmul_mem (hA i') _
      have hm : (m * m) • x ∈ L := by
        rw [mul_smul]
        exact k _ (core_arithmetic_mem_lem_476 k hx)
      have one : ((m * m : ℕ) : ℤ) - s = 1 := by push_cast; linarith
      have hm' : ((m * m : ℕ) : ℤ) • x ∈ L := by rw [natCast_zsmul]; exact hm
      have := sub_mem hm' hs
      rwa [← sub_smul, one, one_smul] at this
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = 0 := by
        funext i'
        simp [p, core_arithmetic_eq_lem_18462]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = Pi.single i x := by
        funext i'
        simp [q, core_arithmetic_eq_lem_18462, Pi.single_apply]
      have := hL'.2 i
      simpa [r, hp, hq] using this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - sumMatrixDef_8 A _ i = y (_ - sumMatrixDef_8 A _ i)
  rw [map_sub, sum_eq_of_matrix_lem_318, sum_eq_of_matrix_lem_318, map_sum]
  simp only [map_zsmul]
  rfl

end

end ArtinGaloisNs2724

open ArtinGaloisNs2724 in
theorem artin_galois_eq_lem_6468 : IsAbelianHeightsExistsPred160 := by
  intro g k Γ X
  obtain ⟨T, l, z, ⟨i₀, d, d₁, retract⟩, reflect⟩ := sum_exists_lem_352 X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ CoreArithmeticNs2670 (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := core_arithmetic_eq_lem_17372 fun _ : Fin 8 => X.absDef_314
  obtain ⟨W, w, lin⟩ : ∃ W, MatrixLinearNs1282 W ∧ IsMatrixMatrixExistsPred6 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := core_arithmetic_eq_lem_18712 z.sp
    obtain ⟨-, s, w₂⟩ := det_ne_zero_lem_80 block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (linear_recurrence_eq_of_computable_lem a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (core_arithmetic_exists_lem_216 w) (core_arithmetic_exists_lem_216 block)
  have back : IsMatrixMatrixExistsPred6 _ W T.symm.toLinearMap := (s'.matrix_linear_prop_of_mvpoly_poly_lem_16 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.matrix_linear_prop_of_mvpoly_poly_lem_16 s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (matrix_linear_iff_of_submodule_lem_24 i ∘ₗ T.toLinearMap) ∘ₗ coreArithmeticDef_224 q.symm
  let ψ (i : Fin 8) := coreArithmeticDef_224 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (coreArithmeticDef_224 q (T.symm a)) = matrix_linear_iff_of_submodule_lem_24 i a :=
    congrArg (matrix_linear_iff_of_submodule_lem_24 i) ((congrArg T (core_arithmetic_lt_lem_486 q.symm _)).trans (T.apply_symm_apply a))
  have artinGaloisDef_450 (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ MatrixLinearNs2444 _ := by
    simpa only [core_arithmetic_lt_lem_486] using core_arithmetic_mem_lem_488 q (z.low (coreArithmeticDef_224 q.symm a) o)
  have isometry (a b) : ∑ i, IsMatrixSumEqPred2 (φ i a) (φ i b) = IsMatrixSumEqPred2 a b :=
    ((sum_iff_lem_24 _ _).symm.trans (z.sp _ _)).trans (matrix_eq_lem_194 q.symm a b)
  have reindex : IsMatrixMatrixExistsPred6 (W.submatrix q q) W (coreArithmeticDef_224 q.symm) := by simpa using matrix_exists_lem_286 q.symm (W.submatrix q q)
  have down (i) : IsMatrixMatrixExistsPred6 _ _ (φ i) := core_arithmetic_prop_of_matrix_lem_56 reindex (core_arithmetic_prop_of_matrix_lem_56 lin (matrix_eq_lem_2846 i))
  have up (i) : IsMatrixMatrixExistsPred6 _ _ (ψ i) := core_arithmetic_prop_of_matrix_lem_56 (core_arithmetic_prop_of_matrix_lem_56 (matrix_eq_lem_2964 (W := fun _ : Fin 8 => X.Ω) i) back) (matrix_exists_lem_286 q W)
  have sum (a) : ∑ i, ψ i (φ i a) = a := by
    have glue : ∑ i, inj (m := fun _ : Fin 8 => Fin g) i (matrix_linear_iff_of_submodule_lem_24 i (T (coreArithmeticDef_224 q.symm a))) = T (coreArithmeticDef_224 q.symm a) := by
      refine Prod.ext (funext fun ⟨j, x⟩ => ?_) (funext fun ⟨j, x⟩ => ?_) <;>
        simp [inj, core_arithmetic_exists_of_log_surj_lem, matrix_linear_iff_of_submodule_lem_24, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, apply_ite, ite_apply,
          LinearMap.funLeft_apply]
    change ∑ i, coreArithmeticDef_224 q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i (matrix_linear_iff_of_submodule_lem_24 i (T (coreArithmeticDef_224 q.symm a))))) = a
    rw [← map_sum, ← map_sum, glue, T.symm_apply_apply, core_arithmetic_lt_lem_486]
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = (φ i a' : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact ⟨_, fun i => (hx i).symm.trans (congrArg _ (pi i (core_arithmetic_exists_of_log_surj_lem x)).symm)⟩
  obtain ⟨Φ, hΦ⟩ := core_arithmetic_eq_lem_12698 X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) (MatrixLinearNs2444 _)
    (fun a o => low a fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => by
      obtain ⟨a', m, h⟩ := core_arithmetic_exists_lem_1028 X z σ (core_arithmetic_mem_lem_488 q.symm o)
      refine ⟨coreArithmeticDef_224 q a', core_arithmetic_mem_lem_488 q m, fun i => (h i).trans ?_⟩
      change _ = ((matrix_linear_iff_of_submodule_lem_24 i (T (coreArithmeticDef_224 q.symm (coreArithmeticDef_224 q a'))) : PolynomialRingsStruct384 (Fin g)) : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice)
      rw [show coreArithmeticDef_224 q.symm (coreArithmeticDef_224 q a') = a' from core_arithmetic_lt_lem_486 q.symm a']
  have h_subset_hyp_244 (σ) (a a' : PolynomialRingsStruct384 (Fin (8 * g))) (e : Φ σ a = a') (i : Fin 8) :
      X.action σ (l • φ i a : PolynomialRingsStruct384 (Fin g)) = (l • φ i a' : PolynomialRingsStruct384 (Fin g)) := by
    obtain ⟨c, hc⟩ := move σ a
    rw [QuotientAddGroup.mk_nsmul, map_nsmul, hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem,
      ← smul_sub, ← map_sub]
    exact z.up _ (core_arithmetic_mem_lem_488 q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e))) i
  have law (σ) := X.matrixLinearDef_40 (core_arithmetic_eq_lem_10964 q w) down isometry z.ne (fun a o i => z.up _ (core_arithmetic_mem_lem_488 q.symm o) i) σ
    (u := Φ σ) (h_subset_hyp_244 σ)
  let Y : PolynomialRingsNs1366 (8 * g) 1 Γ := ⟨W.submatrix q q, MatrixLinearNs2444 _, Φ, core_arithmetic_eq_lem_10964 q w, one_ne_zero, le_rfl,
    fun l o => by rwa [one_smul], fun σ => (law σ).1, fun σ => (law σ).2⟩
  choose N matrixLinearDef_1332 hN using fun i : Fin 8 => sum_eq_lem_1394 X.absDef_314 (core_arithmetic_eq_lem_10964 q w) up (Pi.single i 1)
  choose P _ hP using fun i : Fin 8 => sum_eq_lem_1394 (core_arithmetic_eq_lem_10964 q w) X.absDef_314 down (Pi.single i 1)
  obtain ⟨Q, core_arithmetic_le_lem_4244, hQ⟩ := sum_eq_lem_1394 (core_arithmetic_eq_lem_10964 q w) X.absDef_314 down d
  have hN' (i a) : N i (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (ψ i a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hP' (i a) : P i (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (φ i a) := by
    rw [hP]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' (i : Fin 8) : Hom X Y := ⟨ψ i, (N i).toLinearMap, hN' i, (matrixLinearDef_1332 i).1, fun a o => low _ fun j => by
    rw [artinGaloisDef_450]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun j => by
      change X.action σ (φ j (ψ i a) : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = (φ j (ψ i a') : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice)
      rw [artinGaloisDef_450, artinGaloisDef_450]
      split_ifs
      · exact e
      · rw [QuotientAddGroup.mk_zero, map_zero]⟩
  let χ : Hom Y X := ⟨∑ i, d i • φ i, Q.toLinearMap, hQ', core_arithmetic_le_lem_4244.1, fun a o => by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact retract _ (core_arithmetic_mem_lem_488 q.symm o), fun σ a a' e => by
      obtain ⟨c, hc⟩ := move σ a
      have m := retract _ (core_arithmetic_mem_lem_488 q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)))
      change _ = ((∑ i, d i • φ i (a' : PolynomialRingsStruct384 (Fin (8 * g))) : PolynomialRingsStruct384 (Fin g)) : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul,
        map_sum, map_zsmul, hc]
      have : ((∑ i, d i • φ i c : PolynomialRingsStruct384 (Fin g)) : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = ((∑ i, d i • φ i a' : PolynomialRingsStruct384 (Fin g)) :) := by
        rw [QuotientAddGroup.eq_iff_sub_mem, ← Finset.sum_sub_distrib]
        simp only [← smul_sub, ← map_sub]
        exact m
      simpa only [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul] using this⟩
  refine ⟨Y, ψ', χ, i₀, fun i => ⟨fun x y => ?_, fun a o => ?_⟩, ⟨d, d₁, fun i x => ?_⟩, fun b => ?_, fun b => ?_⟩
  · refine core_arithmetic_exists_lem_1374.induction_on₂ (p := fun x y => sym (N i x) (N i y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', core_arithmetic_eq_lem_3842, core_arithmetic_eq_lem_3842, ← isometry]
    simp [artinGaloisDef_450, apply_ite, ite_apply, core_arithmetic_exists_lem_688]
  · have m := core_arithmetic_mem_lem_488 q.symm o
    change coreArithmeticDef_224 q.symm (coreArithmeticDef_224 q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i a))) ∈ _ at m
    exact reflect i a (by rwa [show coreArithmeticDef_224 q.symm (coreArithmeticDef_224 q _) = _ from core_arithmetic_lt_lem_486 q.symm _] at m)
  · refine core_arithmetic_exists_lem_1374.induction_on (p := fun x => Q (N i x) = d i • x) x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
    rw [hN', hQ']
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, artinGaloisDef_450, smul_ite, smul_zero]
    ext <;> simp [linear_recurrence_eq_of_computable_lem]
  · exact ⟨fun i => φ i b, (sum b).symm⟩
  · refine ⟨fun i => P i b, core_arithmetic_exists_lem_1374.induction_on (p := fun x => x = ∑ i, N i (P i x)) b
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_⟩
    simp only [hP', hN']
    conv_lhs => rw [← sum a]
    ext <;> simp [linear_recurrence_eq_of_computable_lem, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

end CoreArithmeticNs2522.RelativeForm
