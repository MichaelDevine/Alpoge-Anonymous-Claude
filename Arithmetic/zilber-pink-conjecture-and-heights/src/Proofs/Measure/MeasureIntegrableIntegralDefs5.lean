import Proofs.WittVector.IntegralWittNumberField
import Proofs.Metric.DistLogNnrealLe16

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_10020 AuxNs355 NumberField aux_sym_4249.AuxNs1028

structure AuxStruct6 where
  F : Type
  [aux_sym_4696 : Field F]
  [aux_sym_1319 : NumberField F]
  A₀ : aux_sym_279
  d₀ : AuxNs273 A₀
  B : AuxNs4244 A₀ F
  dg : NumberFieldMatrixLogStruct d₀ B
attribute [instance] AuxStruct6.aux_sym_4696 AuxStruct6.aux_sym_1319

namespace AuxStruct6
variable (A : AuxStruct6)
abbrev toAuxStruct53 : AuxStruct53 A.F := A.B.toAuxStruct53
abbrev M : aux_sym_3844.{0} A.F := A.B.toAuxStruct53.M
abbrev aux_sym_47 := A.B.toAuxStruct53.act
abbrev AuxStruct4 : Type := 𝓞 A.F
abbrev aux_sym_7730 : Type := Pair A.F
def dim : ℝ := Module.finrank ℚ A.F
abbrev aux_sym_81 (P : A.aux_sym_7730) := A.A₀.res P.1
abbrev aux_sym_27 (P : A.aux_sym_7730) : A.M.Sub Unit →o (A.aux_sym_81 P).M.Sub Unit := A.B.red P
abbrev auxDef_6224 (P : A.aux_sym_7730) (y : A.M.F) : (A.aux_sym_81 P).M.F := A.B.auxDef_6224 P y
abbrev aux_sym_68 (q : Nat.Primes) : aux_sym_9762 (A.M.Sub Unit) := A.B.pl q
abbrev X (q : Nat.Primes) := A.B.X q
abbrev AuxNs457 (S : A.M.Sub Unit) : Prop := A.B.toAuxStruct53.AuxNs457 S
def AuxNs1526 (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.AuxNs457 (y.step a)
abbrev aux_decl_657 (g : aux_sym_4202) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.aux_sym_47.hom g).app Unit T
def aux_sym_377 (S : A.M.Sub Unit) : ℝ := A.dg.deg S
def D (y : A.M.F) : ℝ := -∫ a, A.aux_sym_377 (y.step a)
def AuxNs3026 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := A.aux_sym_377 T + Real.log q * A.B.aux_sym_7820 q T n
def logDef_120 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := A.D y - Real.log q * (A.aux_sym_68 q).b y n

theorem aux_sym_127 : A.M.aux_sym_127 = 1 := A.B.mass
theorem aux_sym_10455 : 1 ≤ A.dim := Nat.one_le_cast.2 Module.finrank_pos
theorem aux_sym_9838 (P : A.aux_sym_7730) (S : A.M.Sub Unit) : aux_sym_3844.aux_sym_6360 (M := (A.aux_sym_81 P).M) (A.aux_sym_27 P S) = aux_sym_3844.aux_sym_6360 S := A.B.aux_sym_9838 P S
theorem aux_eq_lem_1295 (P : A.aux_sym_7730) : A.aux_sym_27 P ⊤ = ⊤ := A.B.aux_eq_lem_1295 P
theorem aux_sym_510 (P : A.aux_sym_7730) (g : aux_sym_4202) (S : A.M.Sub Unit) : A.aux_sym_27 P (A.aux_decl_657 g S) = ((A.aux_sym_81 P).act.hom g).app Unit (A.aux_sym_27 P S) :=
  A.B.aux_sym_510 P g Unit S
theorem aux_eq_zero_lem_858 : A.aux_sym_377 ⊤ = 0 := by
  rw [aux_sym_377, ← A.B.ext_top, A.dg.fld_1886 _ aux_sym_279.aux_sym_5968, A.d₀.aux_eq_zero_lem_858]
theorem aux_lem_32774 : A.aux_sym_377 ⊥ = 0 := by
  rw [aux_sym_377, ← aux_sym_6440.aux_eq_lem_5399 (L' := A.M.Sub Unit) A.B.ext A.B.aux_sym_3179, A.dg.fld_1886 _ aux_sym_279.aux_sym_9692, A.d₀.aux_lem_32774]
theorem aux_le_lem_1636 {S : A.M.Sub Unit} (h : A.AuxNs457 S) : A.aux_sym_377 S ≤ 0 := A.dg.nonpos S h
theorem aux_eq_lem_4328 (g : aux_sym_4202) {S : A.M.Sub Unit} (h : A.AuxNs457 S) : A.aux_sym_377 (A.aux_decl_657 g S) = A.aux_sym_377 S := A.dg.act g S h
theorem aux_eq_lem_12039 (ℓ) (g : aux_sym_4202) (n : A.X ℓ) :
    (A.aux_sym_68 ℓ).aux_sym_10069 (g • n) = (A.aux_sym_68 ℓ).aux_sym_10069 n ∧ g • (AuxNs423.o : A.X ℓ) = AuxNs423.o :=
  ⟨(A.B.aux_sym_2198 ℓ).aux_sym_10069 g n.pt.2, (A.B.aux_sym_2198 ℓ).aux_eq_lem_13819 g⟩
private theorem aux_eq_lem_11099 (ℓ) (g : aux_sym_4202) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.aux_sym_68 ℓ).fld_2693 (A.toAuxStruct53.aux_sym_192 g y) = (A.B.aux_sym_2198 ℓ).aux_decl_812 g ((A.aux_sym_68 ℓ).fld_2693 y) := by
  have hy' : (Set.range (A.toAuxStruct53.aux_sym_192 g y).step).Finite :=
    (hy.image ((A.aux_sym_47.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.aux_sym_68 ℓ).aux_sym_2528 S ∈ (A.aux_sym_68 ℓ).T.C Unit := fun S => ((A.aux_sym_68 ℓ).pure S).1
  refine AuxNs423.ext (Subtype.ext ((A.B.aux_sym_2198 ℓ).aux_eq_lem_13191 g (fun β => (A.aux_sym_68 ℓ).T.aux_sym_7336 _ _ (hC _))
    ((A.aux_sym_68 ℓ).T.fld_1412 _ ((A.aux_sym_68 ℓ).fld_2693 y).pt.2) ((A.aux_sym_68 ℓ).T.fld_1412 _ ((A.aux_sym_68 ℓ).fld_2693 _).pt.2) ((A.aux_sym_68 ℓ).fld_791 y hy) ?_))
  simp only [(A.B.aux_sym_2198 ℓ).aux_sym_9569 g _ _ (hC _)]
  simpa only [← A.B.fld_2772, A.B.fld_1185, AuxStruct53.aux_sym_4406] using (A.aux_sym_68 ℓ).fld_791 _ hy'
theorem aux_eq_lem_8588 (ℓ) (g : aux_sym_4202) (y z : A.M.F) (n : A.X ℓ) :
    (A.aux_sym_68 ℓ).aux_sym_344 (A.toAuxStruct53.aux_sym_192 g y) = g • (A.aux_sym_68 ℓ).aux_sym_344 y ∧
    (A.aux_sym_68 ℓ).b (A.toAuxStruct53.aux_sym_192 g z) (g • n) = (A.aux_sym_68 ℓ).b z n := by
  have key := (A.aux_sym_68 ℓ).aux_sym_7223 _ ((A.B.aux_sym_2198 ℓ).aux_lem_24831 g) (A.toAuxStruct53.aux_sym_192 g)
    (A.toAuxStruct53.aux_lem_11934 g).continuous (A.toAuxStruct53.eq_of_nnreal_lem_290 g)
    (fun y => by rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, A.toAuxStruct53.aux_eq_lem_14757, A.toAuxStruct53.aux_eq_lem_2644])
    fun _ hy => A.aux_eq_lem_11099 ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩

variable {A}
theorem aux_sym_9692 : A.AuxNs457 ⊥ := AuxStruct26.AuxNs457.bot Unit
theorem aux_sym_5968 : A.AuxNs457 ⊤ := AuxStruct26.AuxNs457.top Unit
theorem aux_lem_2807 {S S' : A.M.Sub Unit} (h : A.AuxNs457 S) (h' : A.AuxNs457 S') : A.AuxNs457 (S ⊓ S') := AuxStruct26.AuxNs457.inf h h'
theorem aux_lem_28282 {S S' : A.M.Sub Unit} (h : A.AuxNs457 S) (h' : A.AuxNs457 S') : A.AuxNs457 (S ⊔ S') := AuxStruct26.AuxNs457.sup h h'
theorem aux_lem_15512 (g : aux_sym_4202) {S : A.M.Sub Unit} (h : A.AuxNs457 S) : A.AuxNs457 (A.aux_decl_657 g S) := h.aux_sym_47 g
variable {y z : A.M.F} {δ : ℝ}
theorem AuxNs1526.aux_lem_528 {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.AuxNs457 S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.AuxNs1526 y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ aux_sym_5968, e ▸ aux_sym_9692, hs _ e]
theorem AuxNs1526.aux_lem_14873 (hz : A.AuxNs1526 z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.AuxNs1526 y :=
  AuxNs1526.aux_lem_528 hz.1 (Set.forall_mem_range.2 hz.2) h
theorem AuxNs1526.aux_sym_256 : A.AuxNs1526 0 :=
  AuxNs1526.aux_lem_528 Set.finite_empty (by simp) fun a => by rw [aux_sym_6440.aux_sym_8603]; split_ifs <;> simp
theorem AuxNs1526.aux_sym_294 {S : A.M.Sub Unit} (h : A.AuxNs457 S) : A.AuxNs1526 (aux_sym_6440.aux_sym_294 S) :=
  AuxNs1526.aux_lem_528 (Set.finite_singleton S) (by simpa using h) fun a => by rw [aux_sym_6440.aux_sym_4019]; split_ifs <;> simp
theorem AuxNs1526.smul (h : A.AuxNs1526 y) (ξ : ℝ≥0) : A.AuxNs1526 (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [aux_sym_10020.zero_smul']; exact AuxNs1526.aux_sym_256
  · exact h.aux_lem_14873 fun a => .inr (.inr ⟨_, (aux_sym_6440.aux_sym_10291 hξ y a).symm⟩)
theorem AuxNs1526.aux_sym_366 (h : A.AuxNs1526 y) (c : ℝ) : A.AuxNs1526 (y.aux_sym_366 c) :=
  h.aux_lem_14873 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem AuxNs1526.aux_decl_133 (h : A.AuxNs1526 y) (a : ℝ≥0) : A.AuxNs1526 (y.aux_decl_133 a) :=
  h.aux_lem_14873 fun b => by rw [aux_sym_6440.aux_sym_7525]; split_ifs <;> simp
theorem AuxNs1526.aux_decl_82 (h : A.AuxNs1526 y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.AuxNs1526 (y.aux_decl_82 δ θ hδ) :=
  h.aux_lem_14873 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem AuxNs1526.aux_sym_192 (h : A.AuxNs1526 y) (g : aux_sym_4202) : A.AuxNs1526 (A.toAuxStruct53.aux_sym_192 g y) :=
  ⟨(h.1.image ((A.aux_sym_47.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => aux_lem_15512 g (h.2 a)⟩
theorem AuxNs1526.box (h : A.AuxNs1526 y) (h' : A.AuxNs1526 z) : A.AuxNs1526 (y ⊞₂ z) :=
  ⟨aux_sym_6440.aux_lem_12887 h.1 h'.1, aux_sym_6440.aux_mem_lem_1495 (𝒟 := {S | A.AuxNs457 S}) (fun _ => aux_sym_3844.aux_lem_2566)
    (fun _ => aux_sym_3844.aux_lem_10398) h.1 h'.1 h.2 h'.2⟩

section Reduction
variable (P : A.aux_sym_7730)
theorem aux_sym_4084 (y : A.M.F) (a : ℝ) : (A.auxDef_6224 P y).step a = A.aux_sym_27 P (y.step a) := rfl
theorem eq_of_nnreal_lem_449 (ξ : ℝ≥0) (y : A.M.F) : A.auxDef_6224 P (ξ • y) = ξ • A.auxDef_6224 P y := aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ ξ y
theorem aux_eq_lem_16622 (y : A.M.F) (c : ℝ) : A.auxDef_6224 P (y.aux_sym_366 c) = (A.auxDef_6224 P y).aux_sym_366 c := rfl
theorem eq_of_nnreal_lem_417 (y : A.M.F) (a : ℝ≥0) : A.auxDef_6224 P (y.aux_decl_133 a) = (A.auxDef_6224 P y).aux_decl_133 a :=
  aux_sym_6440.eq_of_nnreal_lem_240 _ _ _ a y
theorem aux_eq_lem_8951 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.auxDef_6224 P (y.aux_decl_82 δ θ hδ) = (A.auxDef_6224 P y).aux_decl_82 δ θ hδ := rfl
theorem aux_lem_31005 (g : aux_sym_4202) (y : A.M.F) : A.auxDef_6224 P (A.toAuxStruct53.aux_sym_192 g y) = (A.aux_sym_81 P).aux_sym_192 g (A.auxDef_6224 P y) :=
  aux_sym_6440.ext (funext fun a => A.aux_sym_510 P g (y.step a))
theorem aux_eq_lem_400 (S : A.M.Sub Unit) : A.auxDef_6224 P (aux_sym_6440.aux_sym_294 S) = aux_sym_6440.aux_sym_294 (A.aux_sym_27 P S) := aux_sym_6440.aux_eq_lem_1166 _ _ _ S
theorem aux_eq_lem_15277 (y : A.M.F) : (A.auxDef_6224 P y).aux_decl_3 = y.aux_decl_3 := aux_sym_6440.aux_eq_lem_5424 _ _ _ y
theorem aux_eq_lem_3563 (y : A.M.F) : (A.auxDef_6224 P y).aux_sym_181 = y.aux_sym_181 := aux_sym_6440.aux_eq_lem_4859 _ _ _ y
theorem aux_eq_lem_7953 (y : A.M.F) : aux_sym_2804 (A.auxDef_6224 P y) = aux_sym_2804 y := (aux_sym_6440.aux_le_lem_396 _ _ _ y y).2
theorem aux_lem_20003 : LipschitzWith 1 (A.auxDef_6224 P) := aux_sym_6440.aux_lem_22837 _ (A.aux_sym_9838 P) (A.aux_eq_lem_1295 P)
theorem aux_le_lem_2150 (y z : A.M.F) : aux_sym_6129 y z ≤ aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P z) := (aux_sym_6440.aux_le_lem_396 _ _ _ y z).1
theorem aux_lem_9393 {y : A.M.F} {R : ℕ} (h : aux_sym_10033.AuxNs2652 y R) : aux_sym_10033.AuxNs2652 (A.auxDef_6224 P y) R :=
  ⟨fun a => congrArg (A.aux_sym_27 P) (h.1 a), (congrArg (A.aux_sym_27 P) h.2.1).trans (A.aux_eq_lem_1295 P),
    (congrArg (A.aux_sym_27 P) h.2.2).trans (aux_sym_6440.aux_eq_lem_5399 _ (A.aux_sym_9838 P))⟩


theorem aux_eq_lem_5384 (y : A.A₀.M.F) : A.auxDef_6224 P (A.B.auxDef_3681 y) = A.A₀.auxDef_6224 P.1 y := aux_sym_6440.ext (funext fun _ => A.B.fld_80 P _)
end Reduction

section Height
variable (A)
variable {y z : A.M.F}
theorem integrable_lem_83 (h : A.AuxNs1526 y) : Integrable fun a => A.aux_sym_377 (y.step a) :=
  aux_sym_6440.integrable_lem_55 h.1 A.aux_sym_377 A.aux_lem_32774 A.aux_eq_zero_lem_858
theorem aux_sym_3481 (h : A.AuxNs1526 y) : 0 ≤ A.D y :=
  neg_nonneg.2 (integral_nonpos fun a => A.dg.nonpos _ (h.2 a))
theorem aux_lem_13119 : A.D 0 = 0 := by
  simp only [D, aux_sym_6440.aux_sym_8603, apply_ite A.aux_sym_377, A.aux_eq_zero_lem_858, A.aux_lem_32774, ite_self, integral_zero, neg_zero]
theorem aux_eq_lem_1792 {S : A.M.Sub Unit} : A.D (aux_sym_6440.aux_sym_294 S) = -A.aux_sym_377 S := by
  have e : (fun a => A.aux_sym_377 ((aux_sym_6440.aux_sym_294 S).step a)) = (Set.Ioc 0 1).indicator fun _ => A.aux_sym_377 S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [aux_sym_6440.aux_eq_lem_13615 S h₀, A.aux_eq_zero_lem_858, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [aux_sym_6440.aux_eq_lem_7326 S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [aux_sym_6440.aux_eq_lem_12890 S h₁, A.aux_lem_32774, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem aux_eq_lem_5493 (g : aux_sym_4202) (h : A.AuxNs1526 y) : A.D (A.toAuxStruct53.aux_sym_192 g y) = A.D y := by
  simp only [D, aux_sym_377, AuxStruct53.aux_sym_4406, A.dg.act g _ (h.2 _)]
theorem aux_sym_2338 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : A.D ((ξ • y).aux_sym_366 c) = ξ * A.D y := by
  have shift : A.D ((ξ • y).aux_sym_366 c) = A.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.aux_sym_377 ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [aux_sym_10020.zero_smul', A.aux_lem_13119, NNReal.coe_zero, zero_mul]
  · simp only [D, aux_sym_6440.aux_sym_10291 hξ]
    rw [Measure.integral_comp_div fun a => A.aux_sym_377 (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem aux_lem_9704 (h : A.AuxNs1526 y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, A.D (y.aux_decl_82 δ θ hδ) ≤ A.D y := by
  simpa only [D, integral_neg] using aux_sym_6440.integral_le_lem_40 h.1 hδ (fun S => -A.aux_sym_377 S) (by rw [A.aux_lem_32774, neg_zero])
    (by rw [A.aux_eq_zero_lem_858, neg_zero]) fun a => neg_nonneg.2 (A.dg.nonpos _ (h.2 a))
theorem le_of_nnreal_lem_203 (h : A.AuxNs1526 y) (a : ℝ≥0) : A.D (y.aux_decl_133 a) ≤ A.D y := by
  refine neg_le_neg (integral_mono (A.integrable_lem_83 h) (A.integrable_lem_83 (h.aux_decl_133 a)) fun b => ?_)
  simp only [aux_sym_6440.aux_sym_7525]
  split_ifs
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.aux_eq_zero_lem_858.symm
  · exact le_rfl
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.aux_lem_32774.symm
theorem aux_eq_lem_9841 (y : A.M.F) (c : ℝ) : A.D (y.aux_sym_366 c) = A.D y :=
  congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.aux_sym_377 (y.step a)) c)
theorem dist_le_of_nnreal_lem_53 (aux_sym_10730 : A.AuxNs1526 y) {r : ℝ} (hy : y.AuxNs381 r) (t : ℝ≥0) :
    ∃ y', A.AuxNs1526 y' ∧ aux_sym_10033.AuxNs2652 y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ A.D y' ≤ t * A.D y ∧ dist y' (t • y) ≤ 2 := by
  have mass : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  obtain ⟨θ, hθ, hD⟩ := A.aux_lem_9704 (aux_sym_10730.smul t) one_pos
  refine ⟨((t • y).aux_decl_82 1 θ one_pos).aux_sym_366 (-θ), ((aux_sym_10730.smul t).aux_decl_82 θ one_pos).aux_sym_366 _,
    AuxNs2793.aux_lem_31817 (hy.smul t) hθ, ?_, ?_⟩
  · rw [aux_eq_lem_9841, ← A.aux_sym_2338 t 0 y, aux_sym_6440.aux_eq_lem_6083]
    exact hD
  · have shift := aux_sym_6440.dist_eq_lem_42 mass ((t • y).aux_decl_82 1 θ one_pos) (-θ)
    have round := aux_sym_6440.dist_le_lem_299 (θ := θ) one_pos (t • y)
    rw [mass, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).aux_decl_82 1 θ one_pos).aux_sym_366 (-θ)) ((t • y).aux_decl_82 1 θ one_pos) (t • y), hθ.2]
end Height
end AuxStruct6

end aux_sym_5167.aux_sym_10058.AuxNs4887
