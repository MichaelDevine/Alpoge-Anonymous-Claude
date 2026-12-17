import Proofs.Matrix.MatrixTraceFinrankEq3
import Proofs.Matrix.MatrixTraceSubmoduleIff2
import Proofs.Matrix.MatrixSubmoduleLinearMap122

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.W
open Matrix Module aux_sym_6671.L
open Lie (Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : MatrixSumStruct n} {K F ι : Type} [Field K] [Field F] [Fintype ι] {O : ValuationSubring K}

section
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
theorem aux_eq_lem_10227 (x : aux_sym_3583 n R) : (ad L R x).map f = ad L S (f ∘ x) := Matrix.ext fun i j => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
    Function.comp_apply]
theorem aux_eq_lem_2050 (A : Matrix ι ι R) (x : ι → R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext (f.map_mulVec A x)
theorem aux_lem_20762 (x y : aux_sym_3583 n R) : f ∘ (ad L R x *ᵥ y) = ad L S (f ∘ x) *ᵥ (f ∘ y) := by rw [aux_eq_lem_2050, aux_eq_lem_10227]
theorem aux_sym_1426 (A B : Matrix ι ι R) : f (A * B).trace = (A.map f * B.map f).trace := by
  rw [← Matrix.map_mul, AddMonoidHom.map_trace f]
theorem aux_eq_lem_6327 (x y : aux_sym_3583 n R) : f (x ⬝ᵥ aux_sym_9261 L R *ᵥ y) = (f ∘ x) ⬝ᵥ aux_sym_9261 L S *ᵥ (f ∘ y) := by
  rw [trace_eq_lem_82, trace_eq_lem_82, aux_sym_1426, aux_eq_lem_10227, aux_eq_lem_10227]
end

def G (_ : MatrixSumStruct n) (K : Type) := aux_sym_3583 n K
instance [CharZero K] : LieRing (G L K) := LT.aux_sym_8942 L K
instance [CharZero K] : LieAlgebra K (G L K) := LT.la L K
instance [CharZero K] : FiniteDimensional K (G L K) := inferInstanceAs (FiniteDimensional K (aux_sym_3583 n K))
def aux_sym_6682 [CharZero K] {V : aux_sym_10453 n K} (h : Sub L V) : LieSubalgebra K (G L K) := ⟨V, fun a b => h _ a _ b⟩
variable (L) in
def aux_sym_10233 (V : aux_sym_10453 n K) : Prop := Sub L V ∧ ∀ x ∈ V, (∀ y ∈ V, ad L K x *ᵥ ad L K x *ᵥ y = 0) → x = 0
section
variable [CharZero K] {V : aux_sym_10453 n K}
theorem aux_sym_10233.aux_sym_9261 (h : aux_sym_10233 L V) : LieAlgebra.IsKilling K (aux_sym_6682 h.1) :=
  aux_iff_lem_702.2 fun x a => Subtype.ext (h.2 _ x.2 fun y m => congrArg Subtype.val (a ⟨y, m⟩))
theorem aux_lem_8060 (s : Sub L V) (h : LieAlgebra.IsKilling K (aux_sym_6682 s)) : aux_sym_10233 L V :=
  ⟨s, fun x m a => congrArg Subtype.val (aux_iff_lem_702.1 h ⟨x, m⟩ fun y => Subtype.ext (a _ y.2))⟩
theorem aux_lem_19419 (h : AuxNs2617 L V) : aux_sym_10233 L V := aux_lem_8060 h.1 <|
  have := (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals K (aux_sym_6682 h.1)).2 fun I _ => eq_bot_iff.2 fun x k => Subtype.ext
    ((h.2 (I.toSubmodule.map V.subtype) (V.map_subtype_le _) (by
      rintro a m _ ⟨b, p, rfl⟩; exact ⟨_, I.lie_mem (x := ⟨a, m⟩) p, rfl⟩) (by
      rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
      exact congrArg (·.1.1) (trivial_lie_zero I I ⟨a, p⟩ ⟨b, q⟩))).le ⟨x, k, rfl⟩)
  inferInstance
theorem aux_sym_10233.aux_sym_1480 (h : aux_sym_10233 L V) {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] (ρ : aux_sym_3583 n K →ₗ[K] End K M)
    (r : ∀ x ∈ V, ∀ y ∈ V, ρ (ad L K x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) {P Q : Submodule K M} (l : Q ≤ P)
    (s : ∀ x ∈ V, ∀ w ∈ P, ρ x w ∈ Q) {m : M} (a : m ∈ P) : ∃ z, (∀ x ∈ V, ρ x z = 0) ∧ m - z ∈ Q :=
  have := h.aux_sym_9261
  (aux_sym_531 (L := aux_sym_6682 h.1) ⟨ρ ∘ₗ V.subtype, fun {x y} => r _ x.2 _ y.2⟩ l (fun x => s _ x.2) a).imp fun _ b =>
    ⟨fun x m => b.1 ⟨x, m⟩, b.2⟩
theorem aux_sym_10233.aux_eq_zero_lem_1417 (h : aux_sym_10233 L V) {P Q : aux_sym_10453 n K} (l : Q ≤ P) (s : ∀ x ∈ V, ∀ w ∈ P, ad L K x *ᵥ w ∈ Q) {m} (a : m ∈ P) :
    ∃ z, (∀ x ∈ V, ad L K x *ᵥ z = 0) ∧ m - z ∈ Q :=
  h.aux_sym_1480 (toLinAlgEquiv'.toLinearMap ∘ₗ aux_sym_5248 L K) (fun x _ y _ => (congrArg toLinAlgEquiv' (aux_eq_lem_5927 x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl)) l s a
theorem aux_sym_10233.aux_sym_3853 (h : aux_sym_10233 L V) {Q : aux_sym_10453 n K} (s : ∀ x ∈ V, ∀ w ∈ V, ad L K x *ᵥ w ∈ Q) : V ≤ Q := fun x m => by
  obtain ⟨z, a, b⟩ := h.aux_eq_zero_lem_1417 (inf_le_left (b := Q)) (fun x p w q => ⟨h.1 x p w q, s x p w q⟩) m
  rw [h.2 z (by simpa using sub_mem m b.1) fun y p => by rw [aux_eq_lem_10312 z y, a y p, neg_zero, mulVec_zero], sub_zero] at b
  exact b.2
end

theorem aux_sym_168 {x : ι → K} (h : x ≠ 0) : ∃ i, x i ≠ 0 ∧ ∀ j, (x i)⁻¹ * x j ∈ O := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 h
  obtain ⟨i, -, b⟩ := Finset.exists_max_image .univ (fun i => O.valuation (x i)) ⟨k, Finset.mem_univ k⟩
  have p := ((Valuation.pos_iff _).2 a).trans_le (b k (Finset.mem_univ k))
  exact ⟨i, (Valuation.pos_iff _).1 p, fun j => (O.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ p, mul_one]; exact b j (Finset.mem_univ j))⟩

variable (O) in
theorem aux_decl_279 {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] (c : M →ₗ[K] ι → K) (i : ∀ x, c x = 0 → x = 0)
    (V : Submodule K M) : ∃ e : ι → M, (∀ p, e p ∈ V ∧ ∀ j, c (e p) j ∈ O) ∧ ∀ w ∈ V, w = ∑ q, c w q • e q := by
  classical
  induction hd : finrank K V using Nat.strong_induction_on generalizing V with | _ d ih =>
  obtain rfl | ⟨y, m, aux_sym_3129⟩ := (eq_or_ne V ⊥).imp_right (Submodule.exists_mem_ne_zero_of_ne_bot ·)
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨k, a, b⟩ := aux_sym_168 (O := O) (mt (i y) aux_sym_3129)
  obtain ⟨x, m, a, b⟩ : ∃ x ∈ V, c x k = 1 ∧ ∀ j, c x j ∈ O :=
    ⟨(c y k)⁻¹ • y, V.smul_mem _ m, by simp [a], by simpa using b⟩
  obtain ⟨e, e1, e2⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun l => one_ne_zero
    (a.symm.trans (l m)))) (V ⊓ LinearMap.ker (.proj k ∘ₗ c)) rfl
  refine ⟨e + Pi.single k (x - ∑ q, c x q • e q), fun p => ?_, fun w v => ?_⟩
  · rw [Pi.add_apply, Pi.single_apply]
    split_ifs
    · refine ⟨add_mem (e1 p).1.1 (sub_mem m (sum_mem fun q _ => V.smul_mem _ (e1 q).1.1)), fun j => ?_⟩
      simp only [map_add, map_sub, map_sum, map_smul, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
      exact add_mem ((e1 p).2 j) (sub_mem (b j) (sum_mem fun q _ => mul_mem (b q) ((e1 q).2 j)))
    · exact (add_zero (e p)).symm ▸ ⟨(e1 p).1.1, (e1 p).2⟩
  · have := e2 (w - c w k • x) ⟨sub_mem v (V.smul_mem _ m), by simp [a]⟩
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc, Finset.sum_sub_distrib,
      ← Finset.smul_sum] at this
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, smul_sub]
    exact (sub_eq_iff_eq_add.1 this).trans (by abel)

variable (φ : O →+* F) (hs : Function.Surjective φ)
include hs
theorem aux_iff_lem_1290 {a : O} : φ a = 0 ↔ O.valuation a < 1 :=
  (SetLike.ext_iff.1 (IsLocalRing.ker_eq_maximalIdeal φ hs) a).trans (O.valuation_lt_one_iff a)
theorem aux_decl_184 [IsAlgClosed K] : IsAlgClosed F := IsAlgClosed.of_exists_root F fun p m i => by
  obtain ⟨q, rfl, d, m'⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective φ hs p) m
  obtain ⟨x, h⟩ := IsAlgClosed.exists_aeval_eq_zero K q (d ▸ (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨q, m', h⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ Subtype.val_injective] at h
  exact ⟨φ y, (Polynomial.eval_map_apply φ y).trans ((congrArg φ h).trans (map_zero φ))⟩
omit [Fintype ι] in
def aux_sym_27 (V : Submodule K (ι → K)) : Submodule F (ι → F) where
  carrier := {x | ∃ b : ι → O, O.subtype ∘ b ∈ V ∧ φ ∘ b = x}
  add_mem' := fun ⟨a, p, q⟩ ⟨b, r, s⟩ => ⟨a + b, add_mem p r, q ▸ s ▸ funext fun _ => map_add φ _ _⟩
  zero_mem' := ⟨0, zero_mem V, funext fun _ => map_zero φ⟩
  smul_mem' := fun c _ ⟨a, p, q⟩ => (hs c).elim fun t e => ⟨t • a, V.smul_mem t.1 p, e ▸ q ▸ funext fun _ => map_mul φ _ _⟩
def matrixDef_219 [DecidableEq ι] (B : LieSubalgebra K (Matrix ι ι K)) : LieSubalgebra F (Matrix ι ι F) where
  carrier := {x | ∃ b : Matrix ι ι O, O.subtype.mapMatrix b ∈ B ∧ φ.mapMatrix b = x}
  add_mem' := fun ⟨a, p, q⟩ ⟨b, r, s⟩ => ⟨a + b, add_mem p r, q ▸ s ▸ map_add _ _ _⟩
  zero_mem' := ⟨0, zero_mem B, map_zero _⟩
  smul_mem' := fun c _ ⟨a, p, q⟩ => (hs c).elim fun t e =>
    ⟨t • a, B.smul_mem t.1 p, e ▸ q ▸ Matrix.ext fun _ _ => map_mul φ _ _⟩
  lie_mem' := fun ⟨a, p, q⟩ ⟨b, r, s⟩ => ⟨a * b - b * a, by rw [map_sub, map_mul, map_mul]; exact B.lie_mem p r, by
    rw [map_sub, map_mul, map_mul, q, s]; rfl⟩
variable {φ hs}
theorem aux_mem_lem_1999 {A B C : aux_sym_10453 n K} (h : ∀ a ∈ A, ∀ b ∈ B, ad L K a *ᵥ b ∈ C) :
    ∀ a ∈ aux_sym_27 φ hs A, ∀ b ∈ aux_sym_27 φ hs B, ad L F a *ᵥ b ∈ aux_sym_27 φ hs C := by
  rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
  exact ⟨_, aux_lem_20762 O.subtype a b ▸ h _ p _ q, aux_lem_20762 φ a b⟩
omit hs in
theorem aux_sym_2057 {a b : aux_sym_3583 n O} (h : ad L K (O.subtype ∘ a) *ᵥ (O.subtype ∘ b) = 0) : ad L F (φ ∘ a) *ᵥ (φ ∘ b) = 0 := by
  rw [← aux_lem_20762] at h ⊢
  exact funext fun i => (congrArg φ (Subtype.ext (congrFun h i))).trans (map_zero φ)
theorem aux_lem_21338 {V : aux_sym_10453 n K} (h : ∀ x ∈ aux_sym_27 φ hs V, (∀ a ∈ aux_sym_27 φ hs V, x ⬝ᵥ aux_sym_9261 L F *ᵥ a = 0) → x = 0) : AuxNs882 L O 1 V :=
  fun x m a j => by_contra fun d => by
    rw [one_smul] at d
    obtain ⟨i, p, q⟩ := aux_sym_168 (O := O) (x := x) fun z => d (z ▸ zero_mem O)
    have := h _ ⟨fun j => ⟨_, q j⟩, V.smul_mem _ m, rfl⟩ (by
      rintro _ ⟨b, r, rfl⟩
      rw [← aux_eq_lem_6327, aux_iff_lem_1290 φ hs, show ((_ : O) : K) = _ from (aux_eq_lem_6327 O.subtype (fun j => ⟨_, q j⟩) b).trans
        (smul_dotProduct (x i)⁻¹ x _), smul_eq_mul, map_mul, map_inv₀]
      exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (a _ r fun k => (b k).2))).trans_lt
        (inv_lt_one_of_one_lt₀ (not_le.1 fun l => d (mul_inv_cancel_left₀ p (x j) ▸
          mul_mem ((O.valuation_le_one_iff _).1 l) (q j)))))
    exact ((aux_iff_lem_1290 φ hs).1 (congrFun this i)).ne (by simp [p])

variable [CharZero K] [CharZero F]
theorem of_matrix_trace_lem_2 [IsAlgClosed K] [DecidableEq ι] {t : K} (ht : t ∉ O) (B : LieSubalgebra K (Matrix ι ι K))
    (pf : ∀ Q : Submodule K (Matrix ι ι K), (∀ a ∈ B, ∀ b ∈ B, a * b - b * a ∈ Q) → ∀ a ∈ B, a ∈ Q)
    (u : ∀ x ∈ B, (∀ a ∈ B, matrixDef_318 O a → (x * a).trace ∈ O) → matrixDef_318 O x) : LieAlgebra.IsKilling F (matrixDef_219 φ hs B) := by
  have := aux_decl_184 φ hs
  obtain ⟨e, e1, e2⟩ := aux_decl_279 O (ι := ι × ι) (LinearMap.pi fun p => entryLinearMap K K p.1 p.2)
    (fun _ h => Matrix.ext fun i j => congrFun h (i, j)) B.toSubmodule
  obtain ⟨e, rfl⟩ : ∃ e' : ι × ι → Matrix ι ι O, e = fun p => O.subtype.mapMatrix (e' p) :=
    ⟨fun p => of fun i j => ⟨_, (e1 p).2 (i, j)⟩, rfl⟩
  have nd : ∀ x : matrixDef_219 φ hs B, (∀ y : matrixDef_219 φ hs B, (x.1 * y.1).trace = 0) → x = 0 := by
    rintro ⟨_, b, m, rfl⟩ a
    have t1 : O.valuation t⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 ht))
    obtain ⟨i, p, q⟩ := aux_sym_168 (O := O) (x := fun o : Option (ι × ι) => o.elim t⁻¹ fun p => (b * e p).trace)
      fun z => ht (inv_eq_zero.1 (congrFun z none) ▸ zero_mem O)
    have := u _ (B.smul_mem _ m) fun c r s => by
      rw [e2 c r, Finset.mul_sum, trace_sum]
      refine sum_mem fun k _ => ?_
      rw [mul_smul_comm, trace_smul, smul_mul_assoc, trace_smul]
      exact mul_mem (s _ _) ((congrArg (_ * · ∈ O) (aux_sym_1426 O.subtype b (e k))).mp (q (some k)))
    refine Subtype.ext (Matrix.ext fun j k => (aux_iff_lem_1290 φ hs).2 ?_)
    rw [← mul_inv_cancel_left₀ p (b j k : K), map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (this j k))).trans_lt (i.casesOn t1 fun p =>
      (aux_iff_lem_1290 φ hs).1 ((aux_sym_1426 φ _ _).trans (a ⟨_, e p, (e1 p).1, rfl⟩)))
  refine of_matrix_trace_lem_4 (matrixDef_219 φ hs B).incl nd fun x a => nd x fun y => (isNilpotent_trace_of_isNilpotent
    (Commute.isNilpotent_mul_right (sub_eq_zero.1 (congrArg Subtype.val (a y))).symm ?_)).eq_zero
  obtain ⟨_, b, m, rfl⟩ := x
  have sp : ∀ a ∈ B, a ∈ Submodule.span K (Set.range fun p => O.subtype.mapMatrix (e p)) := fun a m =>
    e2 a m ▸ sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  refine aux_sym_2859.N.of_matrix_ring_hom_lem_9 O.subtype Subtype.val_injective φ b fun μ h => ?_
  have := aux_sym_2859.N.lt_of_matrix_submodule_lem O (fun k aux_sym_5270 => (O.valuation_le_one (k : O)).eq_of_not_lt fun l => Nat.cast_ne_zero.2 aux_sym_5270
    ((map_natCast φ k).symm.trans ((aux_iff_lem_1290 φ hs).2 l))) (fun p => e2 _ (e1 p).1) (fun p => sp _ (B.lie_mem (e1 p).1 m))
    (fun p i j => by
      rw [show _ - _ = O.subtype.mapMatrix (e p * b - b * e p) by rw [map_sub, map_mul, map_mul]]
      refine (aux_iff_lem_1290 φ hs).1 (congrFun₂ (show φ.mapMatrix _ = 0 from ?_) i j)
      rw [map_sub, map_mul, map_mul]
      exact congrArg Subtype.val (a ⟨_, e p, (e1 p).1, rfl⟩))
    (pf _ (fun a p b q => aux_sym_2859.N.mem_of_matrix_submodule_lem_10 (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact Submodule.subset_span ⟨(p, q), rfl⟩) (sp a p) (sp b q)) _ m) h
  exact ⟨⟨μ, (O.valuation_le_one_iff _).1 this.le⟩, rfl, (aux_iff_lem_1290 φ hs).2 this⟩

omit [CharZero K] in
theorem lift {V : aux_sym_10453 n K} (s : Sub L V) (h : aux_sym_10233 L (aux_sym_27 φ hs V)) {z : aux_sym_3583 n F} (a : ∀ x ∈ aux_sym_27 φ hs V, ad L F x *ᵥ z = 0) :
    ∃ c : aux_sym_3583 n O, φ ∘ c = z ∧ ∀ x ∈ V, ad L K x *ᵥ (O.subtype ∘ c) = 0 := by
  obtain ⟨e, e1, e2⟩ := aux_decl_279 O LinearMap.id (fun _ h => h) V
  obtain ⟨e, rfl⟩ : ∃ e' : Fin n → aux_sym_3583 n O, e = fun p => O.subtype ∘ e' p := ⟨fun p i => ⟨_, (e1 p).2 i⟩, rfl⟩
  let d : aux_sym_3583 n K →ₗ[K] Fin n × Fin n → K := .pi fun p => .proj p.1 ∘ₗ (ad L K (O.subtype ∘ e p.2)).mulVecLin
  have d1 : ∀ x ∈ V, ∀ m, ad L K x *ᵥ m = of (d m).curry *ᵥ x := fun x p m => by
    conv_lhs => rw [e2 x p, sum_eq_of_finset_lem_161, sum_mulVec]
    exact funext fun i => (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun q _ => by
      rw [aux_sym_8511, smul_mulVec]; exact mul_comm _ _)
  obtain ⟨σ, s1, s2⟩ := aux_decl_279 O LinearMap.id (fun _ h => h) (LinearMap.range d)
  let D := d.restrictScalars O ∘ₗ (Algebra.linearMap O K).compLeft (Fin n)
  have D1 : ∀ m p, D m p = (ad L O (e p.2) *ᵥ m) p.1 := fun m p => (congrFun (aux_lem_20762 O.subtype _ m) p.1).symm
  choose m hm using fun q => Submodule.le_of_le_smul_of_le_jacobson_bot (N := LinearMap.range D)
    (Submodule.fg_span (Set.finite_range σ)) (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => by
      obtain ⟨⟨m, r⟩, i⟩ := s1 q
      obtain ⟨C, hC⟩ : ∃ C : aux_sym_5046 n O, C.map O.subtype = of (d m).curry := ⟨of fun a b => ⟨_, (r ▸ i) (a, b)⟩, rfl⟩
      have c1 : ∀ a, O.subtype ∘ a ∈ V → O.subtype ∘ (C *ᵥ a) = ad L K (O.subtype ∘ a) *ᵥ m := fun a p => by
        rw [aux_eq_lem_2050, hC, d1 _ p]
      obtain ⟨⟨z, t⟩, aux_sym_7014, aux_sym_619⟩ := h.aux_sym_1480 (M := aux_sym_3583 n F × F) (LinearMap.mk₂ F (fun x v => (ad L F x *ᵥ v.1 + v.2 • C.map φ *ᵥ x, 0))
        (fun _ _ _ => by simp [aux_sym_5935, add_mulVec, mulVec_add, add_add_add_comm])
        (fun c _ v => by simp [aux_sym_8511, smul_mulVec, mulVec_smul, smul_comm c v.2])
        (fun _ _ _ => by simp [mulVec_add, add_smul, add_add_add_comm]) fun _ _ _ => by simp [mulVec_smul, mul_smul]) (by
          rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
          have : C *ᵥ ad L O a *ᵥ b + ad L O b *ᵥ C *ᵥ a = ad L O a *ᵥ C *ᵥ b := Subtype.val_injective.comp_left (show
              O.subtype ∘ _ + O.subtype ∘ _ = O.subtype ∘ _ by
            rw [c1 _ (aux_lem_20762 O.subtype a b ▸ s _ p _ q), aux_lem_20762, aux_lem_20762, aux_lem_20762, c1 a p, c1 b q, ← aux_sym_211])
          replace this : φ ∘ _ + φ ∘ _ = φ ∘ _ := funext fun i => (map_add φ _ _).symm.trans (congrArg φ (congrFun this i))
          simp only [aux_eq_lem_2050, aux_eq_lem_10227] at this
          refine LinearMap.ext fun v => Prod.ext ?_ (sub_self _).symm
          simp only [LinearMap.mk₂_apply, LinearMap.sub_apply, End.mul_apply, Prod.fst_sub, mulVec_add, mulVec_smul, ← this,
            aux_sym_211 (φ ∘ a) (φ ∘ b) v.1]
          module) (Q := LinearMap.ker (.snd F _ F)) le_top (fun _ _ _ _ => rfl) (m := (0, 1)) trivial
      obtain rfl : 1 = t := sub_eq_zero.1 aux_sym_619
      obtain ⟨z, rfl⟩ := hs.comp_left z
      rw [← neg_add_cancel_left (D z) (σ q), s2 (D z + σ q) (add_mem ⟨_, rfl⟩ (s1 q).1)]
      refine Submodule.add_mem_sup (neg_mem ⟨z, rfl⟩) (sum_mem fun p _ => ?_)
      rw [show LinearMap.id (D z + σ q) p = ((ad L O (e p.2) *ᵥ z + C *ᵥ e p.2) p.1 : O) from congrArg₂ _ (D1 z p)
        ((congrFun r p).symm.trans (congrFun (c1 _ (e1 p.2).1) p.1).symm)]
      refine Submodule.smul_mem_smul ((IsLocalRing.ker_eq_maximalIdeal φ hs).le ((map_add φ _ _).trans (.trans ?_
        (congrFun (congrArg Prod.fst (aux_sym_7014 _ ⟨_, (e1 p.2).1, rfl⟩)) p.1)))) (Submodule.subset_span ⟨p, rfl⟩)
      exact congrArg₂ _ (congrFun (aux_lem_20762 φ _ _) _) ((congrFun (aux_eq_lem_2050 φ _ _) _).trans (one_mul _).symm)))
    (Submodule.subset_span ⟨q, rfl⟩)
  obtain ⟨z, rfl⟩ := hs.comp_left z
  refine ⟨z - ∑ p, (ad L O (e p.2) *ᵥ z) p.1 • m p, funext fun i => ?_, fun x p => ?_⟩
  · have : ∀ p : Fin n × Fin n, φ ((ad L O (e p.2) *ᵥ z) p.1) = 0 := fun p =>
      congrFun ((aux_lem_20762 φ _ _).trans (a _ ⟨_, (e1 p.2).1, rfl⟩)) p.1
    simp [this]
  · refine (d1 x p _).trans ((congrArg (fun v => of (Function.curry v) *ᵥ x) ((map_sub D z _).trans
      (sub_eq_zero.2 ((s2 (D z) ⟨_, rfl⟩).trans ?_)))).trans (zero_mulVec x))
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, hm]; exact congrArg (· • σ p) (D1 z p)

end aux_sym_6671.aux_sym_3199.W
