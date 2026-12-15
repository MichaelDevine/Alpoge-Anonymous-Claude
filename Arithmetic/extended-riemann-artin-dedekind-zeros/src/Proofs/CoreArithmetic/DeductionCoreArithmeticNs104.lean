import Mathlib
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart2

namespace Deduction

namespace ArtinGaloisNs1706

namespace CoreArithmeticNs1882

variable {A : Type*} [AddCommGroup A]

private structure CoreArithmeticNs104 (X Y Z : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] where
  f : X →+ Y
  g : Y →+ Z
  hf : Function.Injective f
  hg : Function.Surjective g
  hfg : Function.Exact f g
  MatrixLinearNs922 : X →+ X
  MatrixLinearNs900 : X →+ X
  PB : Y →+ Y
  MatrixLinearNs1976 : Y →+ Y
  TensorLiouvilleNs122 : Z →+ Z
  IsPolynomialRingsExistsPred166 : Z →+ Z
  IsCombinatoricsGraphLePred42 : ∀ a, f (MatrixLinearNs922 a) = PB (f a)
  mvpolyPolyProdDef_12 : ∀ a, f (MatrixLinearNs900 a) = MatrixLinearNs1976 (f a)
  IsAbelianHeightsLePred110 : ∀ b, g (PB b) = TensorLiouvilleNs122 (g b)
  matrixDetDef_12 : ∀ b, g (MatrixLinearNs1976 b) = IsPolynomialRingsExistsPred166 (g b)
  prop_fld_640 : ∀ b, PB (MatrixLinearNs1976 b) = 0
  prop_fld_1854 : ∀ b, MatrixLinearNs1976 (PB b) = 0

namespace CoreArithmeticNs104

private def swap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) : CoreArithmeticNs104 X Y Z where
  f := K.f
  g := K.g
  hf := K.hf
  hg := K.hg
  hfg := K.hfg
  MatrixLinearNs922 := K.MatrixLinearNs900
  MatrixLinearNs900 := K.MatrixLinearNs922
  PB := K.MatrixLinearNs1976
  MatrixLinearNs1976 := K.PB
  TensorLiouvilleNs122 := K.IsPolynomialRingsExistsPred166
  IsPolynomialRingsExistsPred166 := K.TensorLiouvilleNs122
  IsCombinatoricsGraphLePred42 := K.mvpolyPolyProdDef_12
  mvpolyPolyProdDef_12 := K.IsCombinatoricsGraphLePred42
  IsAbelianHeightsLePred110 := K.matrixDetDef_12
  matrixDetDef_12 := K.IsAbelianHeightsLePred110
  prop_fld_640 := K.prop_fld_1854
  prop_fld_1854 := K.prop_fld_640

private def coreArithmeticDef_546 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) : K.MatrixLinearNs922.ker →+ K.PB.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.f (x : X), by
    rw [AddMonoidHom.mem_ker, ← K.IsCombinatoricsGraphLePred42, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.f (x : X) y))

private def coreArithmeticDef_2334 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) : K.PB.ker →+ K.TensorLiouvilleNs122.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.g (x : Y), by
    rw [AddMonoidHom.mem_ker, ← K.IsAbelianHeightsLePred110, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.g (x : Y) y))

private def IsCoreArithmeticEqPred1214 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) :
    (K.MatrixLinearNs922.ker ⧸ K.MatrixLinearNs900.range.addSubgroupOf K.MatrixLinearNs922.ker) →+
      (K.PB.ker ⧸ K.MatrixLinearNs1976.range.addSubgroupOf K.PB.ker) :=
  QuotientAddGroup.map _ _ K.coreArithmeticDef_546 (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.f a, by rw [← K.mvpolyPolyProdDef_12, ha]; rfl⟩)

private def polynomialRingsDef_1002 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) :
    (K.PB.ker ⧸ K.MatrixLinearNs1976.range.addSubgroupOf K.PB.ker) →+
      (K.TensorLiouvilleNs122.ker ⧸ K.IsPolynomialRingsExistsPred166.range.addSubgroupOf K.TensorLiouvilleNs122.ker) :=
  QuotientAddGroup.map _ _ K.coreArithmeticDef_2334 (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.g a, by rw [← K.matrixDetDef_12, ha]; rfl⟩)

private theorem convex_measure_prop_lem_20 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) (c : K.TensorLiouvilleNs122.ker) :
    ∃ p : X × Y, K.g p.2 = c ∧ K.f p.1 = K.PB p.2 := by
  obtain ⟨b, hb⟩ := K.hg c
  have h0 : K.g (K.PB b) = 0 := by rw [K.IsAbelianHeightsLePred110, hb, AddMonoidHom.mem_ker.mp c.2]
  obtain ⟨a, ha⟩ := (K.hfg (K.PB b)).mp h0
  exact ⟨(a, b), hb, ha⟩

private theorem core_arithmetic_mem_lem_716 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) (a : X) (b : Y) (h : K.f a = K.PB b) :
    a ∈ K.MatrixLinearNs900.ker := by
  rw [AddMonoidHom.mem_ker]
  apply K.hf
  rw [K.mvpolyPolyProdDef_12, h, K.prop_fld_1854, map_zero]

private theorem core_arithmetic_mem_lem_626 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) (a a' : X) (b b' : Y) (hb : K.g b = K.g b')
    (ha : K.f a = K.PB b) (ha' : K.f a' = K.PB b') : a - a' ∈ K.MatrixLinearNs922.range := by
  have h0 : K.g (b - b') = 0 := by rw [map_sub, hb, sub_self]
  obtain ⟨x, hx⟩ := (K.hfg (b - b')).mp h0
  refine ⟨x, K.hf ?_⟩
  rw [K.IsCombinatoricsGraphLePred42, hx, map_sub, map_sub, ha, ha']

private noncomputable def coreArithmeticDef_108 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) (c : K.TensorLiouvilleNs122.ker) :
    K.MatrixLinearNs900.ker ⧸ K.MatrixLinearNs922.range.addSubgroupOf K.MatrixLinearNs900.ker :=
  QuotientAddGroup.mk ⟨(Classical.choose (K.convex_measure_prop_lem_20 c)).1,
    K.core_arithmetic_mem_lem_716 _ _ (Classical.choose_spec (K.convex_measure_prop_lem_20 c)).2⟩

private theorem core_arithmetic_eq_lem_3786 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) (c : K.TensorLiouvilleNs122.ker) (a : X) (b : Y) (hb : K.g b = c)
    (ha : K.f a = K.PB b) :
    K.coreArithmeticDef_108 c = QuotientAddGroup.mk ⟨a, K.core_arithmetic_mem_lem_716 a b ha⟩ := by
  have hs := Classical.choose_spec (K.convex_measure_prop_lem_20 c)
  unfold coreArithmeticDef_108
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have := K.core_arithmetic_mem_lem_626 a _ b _ (hb.trans hs.1.symm) ha hs.2
  have e : (↑(-(⟨(Classical.choose (K.convex_measure_prop_lem_20 c)).1,
      K.core_arithmetic_mem_lem_716 _ _ hs.2⟩ : K.MatrixLinearNs900.ker) + ⟨a, K.core_arithmetic_mem_lem_716 a b ha⟩) : X) =
      a - (Classical.choose (K.convex_measure_prop_lem_20 c)).1 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  rw [e]
  exact this

private noncomputable def sumDef_228 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) :
    K.TensorLiouvilleNs122.ker →+ (K.MatrixLinearNs900.ker ⧸ K.MatrixLinearNs922.range.addSubgroupOf K.MatrixLinearNs900.ker) :=
  AddMonoidHom.mk' K.coreArithmeticDef_108 (fun c c' => by
    have h1 := Classical.choose_spec (K.convex_measure_prop_lem_20 c)
    have h2 := Classical.choose_spec (K.convex_measure_prop_lem_20 c')
    rw [K.core_arithmetic_eq_lem_3786 (c + c') ((Classical.choose (K.convex_measure_prop_lem_20 c)).1 +
      (Classical.choose (K.convex_measure_prop_lem_20 c')).1)
      ((Classical.choose (K.convex_measure_prop_lem_20 c)).2 + (Classical.choose (K.convex_measure_prop_lem_20 c')).2)
      (by rw [map_add, h1.1, h2.1]; rfl) (by rw [map_add, map_add, h1.2, h2.2])]
    rfl)

private theorem core_arithmetic_eq_lem_9712 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) (c : K.TensorLiouvilleNs122.ker) : K.sumDef_228 c = K.coreArithmeticDef_108 c := rfl

private noncomputable def delta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) :
    (K.TensorLiouvilleNs122.ker ⧸ K.IsPolynomialRingsExistsPred166.range.addSubgroupOf K.TensorLiouvilleNs122.ker) →+
      (K.MatrixLinearNs900.ker ⧸ K.MatrixLinearNs922.range.addSubgroupOf K.MatrixLinearNs900.ker) :=
  QuotientAddGroup.lift _ K.sumDef_228 (by
    intro c hc
    rw [AddSubgroup.mem_addSubgroupOf] at hc
    obtain ⟨c', hc'⟩ := hc
    obtain ⟨b', hb'⟩ := K.hg c'
    rw [AddMonoidHom.mem_ker, core_arithmetic_eq_lem_9712,
      K.core_arithmetic_eq_lem_3786 c 0 (K.MatrixLinearNs1976 b') (by rw [K.matrixDetDef_12, hb', hc']) (by rw [map_zero, K.prop_fld_640])]
    rfl)


private theorem core_arithmetic_eq_lem_17440 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) (x : K.MatrixLinearNs922.ker) :
    K.IsCoreArithmeticEqPred1214 (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.coreArithmeticDef_546 x) := rfl

private theorem core_arithmetic_eq_lem_5590 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) (x : K.PB.ker) :
    K.polynomialRingsDef_1002 (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.coreArithmeticDef_2334 x) := rfl

private theorem core_arithmetic_eq_lem_3874 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) (c : K.TensorLiouvilleNs122.ker) :
    K.delta (QuotientAddGroup.mk c) = K.coreArithmeticDef_108 c := rfl

private theorem core_arithmetic_prop_lem_912 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) : Function.Exact K.IsCoreArithmeticEqPred1214 K.polynomialRingsDef_1002 := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    rw [core_arithmetic_eq_lem_5590, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨c', hc'⟩ := h
    have norm_le_lem_26 : K.IsPolynomialRingsExistsPred166 c' = K.g (x : Y) := hc'
    obtain ⟨b', hb'⟩ := K.hg c'
    have h0 : K.g ((x : Y) - K.MatrixLinearNs1976 b') = 0 := by rw [map_sub, K.matrixDetDef_12, hb', norm_le_lem_26, sub_self]
    obtain ⟨a, ha⟩ := (K.hfg _).mp h0
    have hPa : K.MatrixLinearNs922 a = 0 := K.hf (by
      rw [K.IsCombinatoricsGraphLePred42, ha, map_sub, K.prop_fld_640, AddMonoidHom.mem_ker.mp x.2, sub_zero, map_zero])
    refine ⟨QuotientAddGroup.mk ⟨a, hPa⟩, ?_⟩
    rw [core_arithmetic_eq_lem_17440, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    refine ⟨b', ?_⟩
    show K.MatrixLinearNs1976 b' = -(K.f a) + (x : Y)
    rw [ha]
    abel
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [core_arithmetic_eq_lem_17440, core_arithmetic_eq_lem_5590, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨0, ?_⟩
    show K.IsPolynomialRingsExistsPred166 0 = K.g (K.f (a : X))
    rw [map_zero, (K.hfg (K.f (a : X))).mpr ⟨a, rfl⟩]

private theorem core_arithmetic_prop_lem_3186 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) : Function.Exact K.polynomialRingsDef_1002 K.delta := by
  intro y
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hs := Classical.choose_spec (K.convex_measure_prop_lem_20 c)
  constructor
  · intro h
    rw [core_arithmetic_eq_lem_3874, K.core_arithmetic_eq_lem_3786 c _ _ hs.1 hs.2, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨a'', ha''⟩ := h
    have matrix_linear_eq_lem_2406 : K.MatrixLinearNs922 a'' = (Classical.choose (K.convex_measure_prop_lem_20 c)).1 := ha''
    have det_exists_lem_30 : (Classical.choose (K.convex_measure_prop_lem_20 c)).2 - K.f a'' ∈ K.PB.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ← K.IsCombinatoricsGraphLePred42, matrix_linear_eq_lem_2406, hs.2, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨_, det_exists_lem_30⟩, ?_⟩
    rw [core_arithmetic_eq_lem_5590]
    congr 1
    apply Subtype.ext
    show K.g ((Classical.choose (K.convex_measure_prop_lem_20 c)).2 - K.f a'') = c
    rw [map_sub, hs.1, (K.hfg _).mpr ⟨a'', rfl⟩, sub_zero]
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [core_arithmetic_eq_lem_5590, core_arithmetic_eq_lem_3874,
      K.core_arithmetic_eq_lem_3786 _ 0 (b : Y) rfl (by rw [map_zero, AddMonoidHom.mem_ker.mp b.2])]
    rfl

private theorem core_arithmetic_prop_lem_468 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : CoreArithmeticNs104 X Y Z) : Function.Exact K.delta K.swap.IsCoreArithmeticEqPred1214 := by
  intro y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    have h2 := (core_arithmetic_eq_lem_17440 K.swap a).symm.trans h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
    obtain ⟨b, hb⟩ := h2
    have hb' : K.f (a : X) = K.PB b := hb.symm
    have hc : K.g b ∈ K.TensorLiouvilleNs122.ker := by
      rw [AddMonoidHom.mem_ker, ← K.IsAbelianHeightsLePred110, ← hb', (K.hfg _).mpr ⟨_, rfl⟩]
    refine ⟨QuotientAddGroup.mk ⟨K.g b, hc⟩, ?_⟩
    rw [core_arithmetic_eq_lem_3874, K.core_arithmetic_eq_lem_3786 _ (a : X) b rfl hb']
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hs := Classical.choose_spec (K.convex_measure_prop_lem_20 c)
    rw [core_arithmetic_eq_lem_3874, K.core_arithmetic_eq_lem_3786 c _ _ hs.1 hs.2]
    refine (core_arithmetic_eq_lem_17440 K.swap ⟨(Classical.choose (K.convex_measure_prop_lem_20 c)).1,
      K.core_arithmetic_mem_lem_716 _ _ hs.2⟩).trans ?_
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨(Classical.choose (K.convex_measure_prop_lem_20 c)).2, hs.2.symm⟩

end CoreArithmeticNs104

theorem core_arithmetic_exists_of_inj_surj_lem {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (h_step_hyp_53762 : AddMonoid.End B) (h_step_hyp_42540 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = h_step_hyp_53762 (f a)) (h_step_hyp_31686 : ∀ b, g (h_step_hyp_53762 b) = h_step_hyp_42540 (g b))
    (hA : σA ^ n = 1) (hB : h_step_hyp_53762 ^ n = 1) (hC : h_step_hyp_42540 ^ n = 1) :
    ∃ (f₀ : CardStruct σA n →+ CardStruct h_step_hyp_53762 n) (f₁ : CardStruct h_step_hyp_53762 n →+ CardStruct h_step_hyp_42540 n) (f₂ : CardStruct h_step_hyp_42540 n →+ CoreArithmeticStruct458 σA n)
      (f₃ : CoreArithmeticStruct458 σA n →+ CoreArithmeticStruct458 h_step_hyp_53762 n) (f₄ : CoreArithmeticStruct458 h_step_hyp_53762 n →+ CoreArithmeticStruct458 h_step_hyp_42540 n) (f₅ : CoreArithmeticStruct458 h_step_hyp_42540 n →+ CardStruct σA n),
      Function.Exact f₀ f₁ ∧ Function.Exact f₁ f₂ ∧ Function.Exact f₂ f₃ ∧
      Function.Exact f₃ f₄ ∧ Function.Exact f₄ f₅ ∧ Function.Exact f₅ f₀ := by
  have hpf : ∀ (i : ℕ) (a : A), f ((σA ^ i) a) = (h_step_hyp_53762 ^ i) (f a) := by
    intro i
    induction i with
    | zero => intro a; rfl
    | succ i ih =>
      intro a
      rw [pow_succ', pow_succ']
      exact (hfσ _).trans (congrArg h_step_hyp_53762 (ih a))
  have hpg : ∀ (i : ℕ) (b : B), g ((h_step_hyp_53762 ^ i) b) = (h_step_hyp_42540 ^ i) (g b) := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [pow_succ', pow_succ']
      exact (h_step_hyp_31686 _).trans (congrArg h_step_hyp_42540 (ih b))
  have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : ∀ (m : ℕ) (x : _), f ((∑ i ∈ Finset.range m, σA ^ i) x) =
      (∑ i ∈ Finset.range m, h_step_hyp_53762 ^ i) (f x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero f
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show f ((∑ i ∈ Finset.range m, σA ^ i) x + (σA ^ m) x) =
        (∑ i ∈ Finset.range m, h_step_hyp_53762 ^ i) (f x) + (h_step_hyp_53762 ^ m) (f x)
      rw [map_add, ih, hpf]
  have hsg : ∀ (m : ℕ) (x : _), g ((∑ i ∈ Finset.range m, h_step_hyp_53762 ^ i) x) =
      (∑ i ∈ Finset.range m, h_step_hyp_42540 ^ i) (g x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero g
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show g ((∑ i ∈ Finset.range m, h_step_hyp_53762 ^ i) x + (h_step_hyp_53762 ^ m) x) =
        (∑ i ∈ Finset.range m, h_step_hyp_42540 ^ i) (g x) + (h_step_hyp_42540 ^ m) (g x)
      rw [map_add, ih, hpg]
  let K : CoreArithmeticNs104 A B C :=
    { f := f, g := g, hf := hf, hg := hg, hfg := hfg
      MatrixLinearNs922 := ((1 - σA : AddMonoid.End A) : A →+ A)
      MatrixLinearNs900 := (sumDef_608 σA n : A →+ A)
      PB := ((1 - h_step_hyp_53762 : AddMonoid.End B) : B →+ B)
      MatrixLinearNs1976 := (sumDef_608 h_step_hyp_53762 n : B →+ B)
      TensorLiouvilleNs122 := ((1 - h_step_hyp_42540 : AddMonoid.End C) : C →+ C)
      IsPolynomialRingsExistsPred166 := (sumDef_608 h_step_hyp_42540 n : C →+ C)
      IsCombinatoricsGraphLePred42 := fun a => by
        show f (a - σA a) = f a - h_step_hyp_53762 (f a)
        rw [map_sub, hfσ]
      mvpolyPolyProdDef_12 := fun a => polynomial_rings_eq_of_mvpoly_poly_lem_1140 n a
      IsAbelianHeightsLePred110 := fun b => by
        show g (b - h_step_hyp_53762 b) = g b - h_step_hyp_42540 (g b)
        rw [map_sub, h_step_hyp_31686]
      matrixDetDef_12 := fun b => hsg n b
      prop_fld_640 := fun b => core_arithmetic_le_lem_1398 h_step_hyp_53762 n hB ⟨b, rfl⟩
      prop_fld_1854 := fun b => core_arithmetic_le_lem_2784 h_step_hyp_53762 n hB ⟨b, rfl⟩ }
  exact ⟨K.IsCoreArithmeticEqPred1214, K.polynomialRingsDef_1002, K.delta, K.swap.IsCoreArithmeticEqPred1214, K.swap.polynomialRingsDef_1002, K.swap.delta, K.core_arithmetic_prop_lem_912,
    K.core_arithmetic_prop_lem_3186, K.core_arithmetic_prop_lem_468, K.swap.core_arithmetic_prop_lem_912, K.swap.core_arithmetic_prop_lem_3186, K.swap.core_arithmetic_prop_lem_468⟩

end CoreArithmeticNs1882

end ArtinGaloisNs1706

end Deduction
