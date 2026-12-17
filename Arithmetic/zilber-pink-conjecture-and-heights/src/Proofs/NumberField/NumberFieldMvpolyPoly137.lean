import Proofs.Matrix.MatrixTraceSubmodule25
import Proofs.General.AuxLemmas1497
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq35
import Proofs.NumberField.NumberFieldPolyMatrixEq14
set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace AuxNs893
open aux_sym_9078 aux_sym_2832 NumberField
open aux_sym_3620 (aux_sym_6058 E aux_le_lem_6896)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 AuxStruct196 aux_sym_638)
def auxDef_7275 : Prop := ∀ g M c 𝒯, aux_sym_2832.aux_sym_8606 g M c 𝒯 → ∀ (r : ℕ) (𝔲 : aux_sym_2832.Sub r) R, aux_sym_6058 R → g ≤ R → r ≤ R → M ≤ R →
  (∀ S ∈ 𝔲, S.IsSymm) → AuxNs4273 𝔲 R → ∃ D : AuxNs462 g r M 𝔲, D.n ≤ E 4 R ∧ ∀ i, (D.α i).degree ≤ E 4 R
def numberFieldDef_223 : Prop := auxDef_9514 6 fun g r M 𝔲 D R => ∀ p ∈ aux_sym_10858 g r, ∃ T ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p, AuxStruct196 M 𝔲 T ∧
  ∀ (k : AuxStruct297) [NumberField k], aux_sym_7288.aux_sym_9820 M ∈ k → (∀ i, aux_sym_638 (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (aux_sym_638 (aux_sym_2832.co M T) i)) ∧ (aux_sym_7288.aux_sym_8668 k (aux_sym_638 (aux_sym_2832.co M T))).ncard ≤ E 9 R
def auxDef_5043 : Prop := ∀ (g r : ℕ) (𝔲 : aux_sym_2832.Sub r) R, AuxNs4273 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, auxDef_2505 A) → aux_sym_1601 𝔩 N →
  aux_sym_1601 (aux_decl_215 g 𝔲 ⊔ 𝔩) (N + R)
theorem aux_sym_9622.aux_sym_7269 {k g r M R : ℕ} (l : AuxNs34 k g M) (h : aux_sym_9622 g r M R) : aux_sym_6058 R ∧ g ≤ R ∧ r ≤ R ∧ M ≤ R :=
  ⟨(l.aux_decl_868.E 95).mono h.1, by have := h.2; omega, by have := h.2; omega, (aux_le_lem_6896 95 M).trans h.1⟩
end AuxNs893

namespace aux_sym_2832.aux_sym_6390
open Matrix Complex aux_sym_9078
open aux_sym_3620 (E aux_sym_6058 Le)
variable {g r : ℕ}
theorem aux_lem_23249 {𝔩 : Lie (g + r)} {N : ℕ} (h : AuxNs4273 𝔩.toSubmodule N) : aux_sym_1601 𝔩 N :=
  ⟨1, fun _ => one_mulVec _, h.trans (Submodule.span_mono fun A ⟨a, B, b, e⟩ => ⟨a, B, b, by
    rw [_root_.inv_one, show aux_sym_345 (1 : aux_sym_5458 (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
      Matrix.one_mul, Matrix.mul_one]; exact e⟩)⟩
theorem aux_lem_15651 (m1 : auxDef_11792) {𝔲 : Sub r} {X : ℕ} (h : AuxNs4273 𝔲 X) : AuxNs4273 (aux_decl_215 g 𝔲).toSubmodule X := fun A hA => by
  obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  refine push (s := {A ∈ (aux_decl_215 g 𝔲).toSubmodule | aux_sym_4484 X A}) h
    (linearMapDef_123 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _)
    (fun B b m => ⟨((m1 g r).2.2.1 𝔲 _).2 ⟨_, m, rfl⟩, iff_of_matrix_lem_27.2 fun i j => ?_⟩) S hS
  change ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = aux_sym_241 0 0 0 (aux_sym_10749 ℚ B) i j
  obtain ⟨x | x | x, rfl⟩ := (aux_sym_7858 g r).surjective i <;> obtain ⟨y | y | y, rfl⟩ := (aux_sym_7858 g r).surjective j <;>
    first | (refine ⟨0, by simp, ?_⟩; simp [aux_sym_241, aux_sym_7739]; done) | exact ⟨B x y, b x y, by simp [aux_sym_241, aux_sym_7739]⟩
theorem mem_of_matrix_submodule_lem_6 {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)}
    {N : ℕ} (h : AuxNs4273 U N) (H : AddSubgroup (Matrix m n ℤ)) (hH : ∀ z, aux_sym_10749 ℚ z ∈ U →
      (∀ i j, |z i j| ≤ (2 * (Fintype.card (m × n) * aux_sym_1352 (m × n) N) : ℕ)) → z ∈ H) (a) (ha : aux_sym_10749 ℚ a ∈ U) : a ∈ H := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i j, |a i j| ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun p : m × n => (a p.1 p.2).natAbs).bddAbove
    exact ⟨B, fun i j => by rw [← Int.natCast_natAbs]; exact_mod_cast hB ⟨(i, j), rfl⟩⟩
  induction B generalizing a with
  | zero => exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 (Nat.zero_le _))
  | succ B ih =>
    by_cases c : B + 1 ≤ 2 * (Fintype.card (m × n) * aux_sym_1352 (m × n) N)
    · exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 c)
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_decl_82 h ((aux_sym_9204 ℝ U).smul_mem 2⁻¹ (mem_of_matrix_lem_39 ha))
    generalize Fintype.card (m × n) * aux_sym_1352 (m × n) N = K at c aux_sym_619
    have k : ∀ i j, |z i j| ≤ B ∧ |(a - z) i j| ≤ B := fun i j => by
      have h1 := abs_le.1 (aux_sym_619 i j)
      rw [show ((2⁻¹ : ℝ) • aux_sym_4062 (aux_sym_10749 ℚ a)) i j = 2⁻¹ * (a i j : ℝ) by simp [aux_sym_4062]] at h1
      have h2 : a i j - 2 * z i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.2] : (a i j : ℝ) - 2 * z i j ≤ 2 * K)
      have h3 : 2 * z i j - a i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.1] : 2 * (z i j : ℝ) - a i j ≤ 2 * K)
      have h4 := abs_le.1 (hB i j)
      rw [Matrix.sub_apply, abs_le, abs_le]
      omega
    rw [← add_sub_cancel z a]
    exact add_mem (ih z aux_sym_7014 fun i j => (k i j).1)
      (ih _ (Set.mem_of_eq_of_mem ((matrixLinearMapDef_9 ℚ).map_sub a z) (U.sub_mem ha aux_sym_7014)) fun i j => (k i j).2)
def aux_sym_274 (o : aux_sym_6554 r) : AuxNs4330 r ℚ →ₗ[ℚ] ℚ where
  toFun S := aux_sym_317 o ⬝ᵥ S *ᵥ aux_sym_317 o
  map_add' a b := by simp [add_mulVec]
  map_smul' c a := by simp [smul_mulVec]
theorem aux_sym_6677 (o : aux_sym_6554 r) : aux_sym_4033 1 (aux_sym_274 o) := iff_of_matrix_lem_27.2 fun i j => by
  have e : aux_sym_274 o (single i j 1) = aux_sym_317 o i * aux_sym_317 o j := by
    change aux_sym_317 o ⬝ᵥ single i j 1 *ᵥ aux_sym_317 o = _
    rw [single_mulVec, one_mul]; exact dotProduct_single _ _ _
  have v : ∀ j, aux_sym_317 o j = 0 ∨ aux_sym_317 o j = 1 := fun j => by
    rcases o with _ | p
    · exact .inl rfl
    · simp only [aux_sym_317, Option.elim_some]; split_ifs <;> simp
  rw [of_apply, e]
  rcases v i with a | a <;> rcases v j with b | b <;> rw [a, b]
  exacts [⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
theorem card_le_lem_64 (r : ℕ) : Fintype.card (aux_sym_7288.aux_sym_9930 r) ≤ r * r := (Fintype.card_subtype_le _).trans (by simp)
theorem card_le_lem_201 (r : ℕ) : Fintype.card (aux_sym_6554 r) ≤ r * r + 1 := by
  rw [Fintype.card_option]; exact Nat.add_le_add_right (card_le_lem_64 r) 1
theorem aux_lem_23836 {𝔲 : Sub r} {R : ℕ} (hB : aux_sym_6058 R) (hr : r ≤ R) (h : AuxNs4273 𝔲 R) : ∃ (K : ℕ) (t : Set (aux_sym_6554 r → ℤ)),
    K ≤ E 2 R ∧ (∀ a ∈ t, ∀ o, (a o).natAbs ≤ K) ∧
      ∀ a, a ∈ AddSubgroup.closure t ↔ ∀ v ∈ C.aux_sym_4202 𝔲, ∑ o, (a o : ℚ) * v o = 0 := by
  let lv : (aux_sym_6554 r → ℚ) → Matrix Unit (aux_sym_6554 r) ℚ →ₗ[ℚ] ℚ := fun v => ∑ o, v o • entryLinearMap ℚ ℚ () o
  have e : ∀ v x, lv v x = ∑ o, x () o * v o := fun v x => by
    simp only [lv, LinearMap.sum_apply, LinearMap.smul_apply, entryLinearMap_apply, smul_eq_mul, mul_comm]
  let U : Submodule ℚ (Matrix Unit (aux_sym_6554 r) ℚ) := ⨅ v ∈ C.aux_sym_4202 𝔲, LinearMap.ker (lv v)
  have hU : ∀ x, x ∈ U ↔ ∀ v ∈ C.aux_sym_4202 𝔲, ∑ o, x () o * v o = 0 := fun x => by
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker, e]
  have q : AuxNs2290 U (Fintype.card (Fin r × Fin r) * (1 * R) + 1) := ⟨lv '' {v ∈ C.aux_sym_4202 𝔲 | ∀ o, ∃ z : ℤ,
      |z| ≤ (Fintype.card (Fin r × Fin r) * (1 * R) + 1 : ℕ) ∧ (z : ℚ) = v o}, by
      rintro _ ⟨v, aux_sym_6589, rfl⟩
      refine iff_of_matrix_lem_27.2 fun i o => (aux_sym_6589.2 o).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
      rw [of_apply, e]; simp [single], fun x => (hU x).trans ⟨by
      rintro hx _ ⟨v, aux_sym_6589, rfl⟩
      exact (e v x).trans (hx v aux_sym_6589.1), by
      rintro hx _ (rfl | ⟨S, hS, rfl⟩)
      · exact (e _ x).symm.trans (hx _ ⟨1, ⟨.inl rfl, fun o => ⟨1, by rw [abs_one]; omega, Int.cast_one⟩⟩, rfl⟩)
      · have f : ∀ S, (∑ o, x () o • aux_sym_274 o) S = ∑ o, x () o * C.aux_sym_8218 S o := fun S => by
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rfl
        have := push (s := {0}) h (∑ o, x () o • aux_sym_274 o) (fun B b m => (f _).trans ((e _ x).symm.trans (hx _
          ⟨_, ⟨.inr ⟨_, m, rfl⟩, fun o => ((aux_sym_6677 o).val ⟨B, b, rfl⟩).imp fun z hz =>
            ⟨hz.1.trans (Nat.cast_le.2 (Nat.le_succ _)), hz.2⟩⟩, rfl⟩))) S hS
        rwa [Submodule.span_zero_singleton, Submodule.mem_bot, f] at this⟩⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (Fintype.card (Unit × aux_sym_6554 r) * aux_sym_1352 (Unit × aux_sym_6554 r) (aux_sym_1352 (Unit × aux_sym_6554 r)
    (Fintype.card (Fin r × Fin r) * (1 * R) + 1))) := ⟨_, rfl⟩
  refine ⟨K, {a | (∀ v ∈ C.aux_sym_4202 𝔲, ∑ o, (a o : ℚ) * v o = 0) ∧ ∀ o, (a o).natAbs ≤ K}, ?_, fun a h => h.2,
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have h1 : Fintype.card (Unit × aux_sym_6554 r) ≤ E 1 R := by
      rw [Fintype.card_prod, Fintype.card_unit, one_mul]
      exact (card_le_lem_201 r).trans (aux_sym_3620.aux_sym_10407 hB (((Le.aux_decl_256 hr).mul (Le.aux_decl_256 hr)).add Le.aux_sym_373))
    have h2 := (aux_lem_5208 hB (Nat.zero_le R) hr le_rfl).2.2.2.1
    rw [hK]
    exact aux_sym_3620.aux_sym_302 hB (Le.mono (Le.mul Le.aux_sym_373 (Le.mul (Le.aux_decl_256 h1) (((of_card_lem_71 _ _ h1).mono (j := 10)).val
      ((of_card_lem_71 _ _ h1).val (((Le.aux_decl_256 h2).mul (Le.mul Le.aux_sym_373 (Le.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 1 R)))).add Le.aux_sym_373))))))
  · exact (hU _).1 ((AddSubgroup.closure_le (U.toAddSubgroup.comap ((matrixLinearMapDef_9 ℚ).toAddMonoidHom.comp
      (Pi.constAddMonoidHom Unit (aux_sym_6554 r → ℤ))))).2 (fun a h => (hU _).2 h.1) ha)
  · exact AddSubgroup.mem_closure.2 fun H hH => mem_of_matrix_submodule_lem_6 (aux_lem_6833 q)
      (H.comap (Pi.evalAddMonoidHom (fun _ : Unit => aux_sym_6554 r → ℤ) ())) (fun z aux_sym_7014 aux_sym_619 => hH (a := z ()) ⟨(hU _).1 aux_sym_7014, fun o => by
        have := aux_sym_619 () o
        rw [← hK, ← Int.natCast_natAbs] at this
        exact Nat.cast_le.1 this⟩) (of fun _ => a) ((hU _).2 ha)
theorem le_of_finset_lem_50 {𝔲 : Sub r} {R : ℕ} (hB : aux_sym_6058 R) (hr : r ≤ R) (h : AuxNs4273 𝔲 R) {s : Finset (aux_sym_7288.aux_sym_9930 r)}
    (hs : Function.Injective fun (S : 𝔲) (m : s) => aux_sym_7288.aux_sym_7848 S.1 m.1) (e : 𝔲) (m : s) (h1 : aux_sym_7288.aux_sym_7848 e.1 m.1 = 1)
    (h0 : ∀ m' : s, m' ≠ m → aux_sym_7288.aux_sym_7848 e.1 m'.1 = 0) (m' : aux_sym_7288.aux_sym_9930 r) : (aux_sym_7288.aux_sym_7848 e.1 m').den ≤ E 2 R := by
  let W : Sub r := ⨅ a : {a : s // a ≠ m}, LinearMap.ker (aux_sym_274 (some a.1.1))
  have q : AuxNs2290 W 1 := ⟨Set.range fun a : {a : s // a ≠ m} => aux_sym_274 (some a.1.1), by rintro _ ⟨a, rfl⟩; exact aux_sym_6677 _,
    fun x => by simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Set.forall_mem_range]⟩
  have sp := aux_lem_6833 ((aux_lem_18467 h).aux_decl_208 q)
  obtain ⟨x, x1, aux_sym_9368, aux_sym_9616⟩ : ∃ x ∈ 𝔲 ⊓ W, aux_sym_4484 (aux_sym_1352 (Fin r × Fin r) (aux_sym_1352 (Fin r × Fin r) R + 1)) x ∧ aux_sym_274 (some m.1) x ≠ 0 := by
    by_contra! c
    have := push (s := {0}) sp (aux_sym_274 (some m.1)) (fun B b mm => c _ mm ⟨B, b, rfl⟩) e.1
      ⟨e.2, (Submodule.mem_iInf _).2 fun a => h0 a.1 a.2⟩
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at this
    exact one_ne_zero (h1.symm.trans this)
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := (aux_sym_6677 (some m.1)).val aux_sym_9368
  obtain ⟨w, -, aux_sym_2416⟩ := (aux_sym_6677 (some m')).val aux_sym_9368
  have ex : (⟨x, x1.1⟩ : 𝔲) = (z : ℚ) • e := hs (funext fun a => by
    change aux_sym_274 (some a.1) x = aux_sym_274 (some a.1) ((z : ℚ) • e.1)
    rw [map_smul, smul_eq_mul]
    by_cases c : a = m
    · rw [c, ← aux_sym_619, show aux_sym_274 (some m.1) e.1 = 1 from h1, mul_one]
    · rw [show aux_sym_274 (some a.1) e.1 = 0 from h0 a c, mul_zero]; exact (Submodule.mem_iInf _).1 x1.2 ⟨a, c⟩)
  rw [← aux_sym_619] at aux_sym_9616
  have e2 : aux_sym_7288.aux_sym_7848 e.1 m' = Rat.divInt w z := by
    rw [Rat.divInt_eq_div, eq_div_iff aux_sym_9616, aux_sym_2416, show x = (z : ℚ) • e.1 from congrArg Subtype.val ex, map_smul, mul_comm]
    rfl
  have h2 := (aux_lem_5208 hB (Nat.zero_le R) hr le_rfl).2.2.2.1
  rw [← Int.natCast_natAbs] at aux_sym_7014
  rw [e2]
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 (Int.cast_ne_zero.1 aux_sym_9616)) (Int.natCast_dvd.1 (Rat.den_dvd w z))).trans
    ((Nat.cast_le.1 aux_sym_7014).trans (aux_sym_3620.aux_sym_302 hB (Le.mono ((Le.aux_decl_256 h2).mul (Le.mul Le.aux_sym_373 (((of_card_lem_71 _ _ h2).mono (j := 11)).val
      (((of_card_lem_71 _ _ h2).val (Le.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 1 R))).add Le.aux_sym_373)))))))
theorem aux_lem_23065 (G : AuxStruct184) (l : aux_sym_3875) {M R : ℕ} {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) (hB : aux_sym_6058 R) (hg : g ≤ R) (hr : r ≤ R) :
    D.AuxStruct232 (aux_sym_10858 g r) (E 9 R) := by
  obtain ⟨𝔭, T, a, e, p⟩ := C.aux_eq_lem_14569 G l (g := g) (r := r)
  obtain ⟨f, pf, hf⟩ := exists_of_submodule_lem l.aux_sym_1008 _ (aux_lem_5208 hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) fun A => ⟨a.2.1 A, p A⟩
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  refine ⟨𝔭, T, a, aux_lem_23249 (of_matrix_lem_315 this (aux_sym_3620.up (aux_sym_3620.aux_sym_302 hB (pf.val Le.aux_sym_373).mono))), ?_⟩
  rw [e]
  refine Set.Subset.antisymm (fun _ h => aux_mem_lem_2483 _ h) ?_
  rintro _ ⟨γ, h, T', h', rfl⟩
  exact aux_sym_9938 G l (aux_sym_9218 l h) h'
end aux_sym_2832.aux_sym_6390

namespace aux_sym_2832.C
open Matrix Complex aux_sym_9078 Filter Topology MvPolynomial
open Finsupp (degree mapDomain linearCombination)
open aux_sym_3620 (Le)
theorem aux_lem_12110 (G : AuxStruct184) (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) (aux_sym_9404 : aux_sym_7922) (cl : aux_sym_5538) : AuxNs893.auxDef_7275 := by
  intro g M c₁ 𝒯 hg r 𝔲 R hB hg' hr hM aux_sym_4960 sp
  obtain ⟨K, t, hK', hK, hφ⟩ := aux_sym_6390.aux_lem_23836 hB hr sp
  classical
  have b := aux_sym_9404 g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := aux_eq_lem_14569 G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let A : Set (aux_sym_3063 g r M →₀ ℕ) := {β | ∀ v ∈ aux_sym_4202 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (aux_sym_6554 r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [aux_sym_7558, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have aux_sym_3759 : 0 < Fintype.card (aux_sym_6554 r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  have aux_sym_10678 : Fintype.card (aux_sym_6554 r) * (K + 1) ≤ aux_sym_3620.E 3 R := aux_sym_3620.aux_sym_302 hB (Le.mul (Le.aux_sym_224 (aux_sym_6390.card_le_lem_201 r)
    (((Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 2 hr)).mul (Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 2 hr))).add Le.aux_sym_373)) ((Le.aux_decl_256 hK').add Le.aux_sym_373))
  generalize Fintype.card (aux_sym_6554 r) * (K + 1) = N at dA aux_sym_3759 aux_sym_10678
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  have n1 : n ≤ aux_sym_3620.E 4 R := by
    have := Fintype.card_le_of_injective (fun (i : Fin n) (k : aux_sym_3063 g r M) => (⟨(e.symm i).1 k,
      Nat.lt_succ_of_le ((Finsupp.le_degree k _).trans (dA _ (e.symm i).2).le)⟩ : Fin (N + 1))) fun i j h =>
        e.symm.injective (Subtype.ext (Finsupp.ext fun k => Fin.mk.inj (congrFun h k)))
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin] at this
    exact this.trans (aux_sym_3620.aux_sym_302 hB (((Le.aux_decl_256 aux_sym_10678).add Le.aux_sym_373).pow (Le.aux_decl_256 (aux_sym_3620.up (AuxNs893.R.card_le_lem_140 hB hg' hr hM)))))
  obtain ⟨α, hα, aux_sym_9982⟩ : ∃ α : Fin n → aux_sym_3063 g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', sumDef_207 𝔲 (α i) (α i') := fun i i' => aux_sym_7912.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : aux_sym_6554 r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => aux_sym_9982 (aux_decl_220 c fun _ => K + 1) fun v _ => by rw [sum_eq_lem_514, aux_eq_lem_2537]
  choose ι hι using fun c (k : aux_sym_3063 g r M) => aux_sym_9982 (aux_decl_220 c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [sum_eq_lem_514, map_add, aux_eq_lem_2537, aux_lem_25366, up]
  choose aux_sym_6129 hp using fun c i => aux_sym_9982 (aux_decl_220 c (aux_sym_2926 (α i))) fun v h => by rw [← hα i v h, sum_eq_lem_514, aux_eq_lem_2537, sum_eq_lem_514]
  have aux_sym_5416 : ∀ c β, β + degree β • α (i₀ c) = aux_decl_220 c (aux_sym_2926 β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, aux_lem_25366, finsupp_eq_lem_155]
      conv_lhs => rw [← up k.1]
      simp only [map_add, finsupp_eq_lem_155, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (aux_sym_6554 r → ℤ)), ∃ (m : ℕ) (d : aux_sym_6554 r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ aux_decl_220 c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (aux_sym_6554 r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : aux_sym_6554 r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ aux_decl_220 c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := aux_sym_9982 (aux_decl_220 c fun o => (K + 1 + a o).toNat) fun v aux_sym_6589 => by
        rw [sum_eq_lem_514, aux_eq_lem_2537, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v aux_sym_6589, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h_step_48525, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h_step_48525]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have aux_sym_5479 : ∀ {x : aux_sym_3063 g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, aux_sym_1403 x (aux_decl_220 c d) ≠ 0 := fun h d => by
    rw [prod_eq_of_complex_lem_3]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ aux_sym_10858 g r, ∀ s : Finset (aux_sym_3063 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, sumDef_207 𝔲 β β') →
      ∃ (γ : aux_sym_3063 g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : aux_sym_6554 r → ℕ), ∀ o, aux_sym_2926 β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (aux_sym_2926 β₀), fun o => _ - aux_sym_2926 β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (aux_decl_220 c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (aux_sym_2926 β o : ℤ) - aux_sym_2926 β₀ o) ((hφ _).2 fun v aux_sym_6589 => by
        have := aux_sym_7912.1 (hs β hβ β₀ hβ₀) v aux_sym_6589
        rw [sum_eq_lem_514, sum_eq_lem_514, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : aux_decl_220 c (aux_sym_2926 β) + aux_decl_220 c d₀ + m • α (i₀ c) = aux_decl_220 c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + aux_decl_220 c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = aux_decl_220 c (aux_sym_2926 β) + aux_decl_220 c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [aux_sym_5416]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨aux_decl_220 c d₀ + m • α (i₀ c), degree z₀, aux_iff_lem_1413.1 (by
      rw [aux_eq_lem_2507, aux_eq_lem_9712, h₀]; exact mul_ne_zero (aux_sym_5479 hc _) (pow_ne_zero _ (aux_sym_5479 hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right aux_sym_3759 ?_)
    rw [← aux_eq_lem_11961 dg, ← aux_eq_lem_11961 dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : aux_sym_6554 r → aux_sym_6119 g M, ∀ i, (∀ x : aux_sym_3063 g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → aux_sym_1403 x (α i) ≠ 0) → i ∈ V, aux_sym_4960,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, aux_sym_3895⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, aux_sym_9724, hρ⟩ => ?_, ?_⟩,
    fun π i => aux_sym_9982 _ fun v h => ?_, hom, gen⟩, n1, fun i => (dg i).trans_le (aux_sym_3620.up aux_sym_10678)⟩
  · choose c hc using (b.off T hT).2
    exact aux_sym_5479 hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => aux_sym_1403 (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 aux_sym_3895 i (hc i h)
    have aux_sym_8121 : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → aux_sym_1403 y z = aux_sym_1403 y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right aux_sym_3759 (by rw [← aux_eq_lem_11961 dg, ← aux_eq_lem_11961 dg, e])))) fun T _ => by
          rw [map_sub, eval_eq_of_complex_lem_14, eval_eq_of_complex_lem_14, eq_of_complex_lem_435, eq_of_complex_lem_435, e, sub_self]
      rwa [map_sub, eval_eq_of_complex_lem_14, eval_eq_of_complex_lem_14, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, aux_sym_8790⟩ := aux_sym_1516 (Set.range fun o i => (aux_sym_2926 (α i) o : ℚ)) (fun i => y (aux_sym_6129 c i))
      (fun i => hc _ fun x _ h => hp c i ▸ aux_sym_5479 h _) fun p q h => by
        have := aux_sym_8121 (∑ i, Finsupp.single (aux_sym_6129 c i) (p i)) (∑ i, Finsupp.single (aux_sym_6129 c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (aux_decl_220 c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (aux_sym_2926 (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [sum_prod_eq_of_finset_lem_2, finsupp_eq_lem_18] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have aux_sym_3129 : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ aux_sym_5479 h _
    have aux_sym_2778 : ∀ k, (∀ x : aux_sym_3063 g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (aux_ne_zero_lem_866 _) (hc _ fun x a a' => by
      rw [hι, aux_eq_lem_2507, finsupp_eq_lem_18, pow_one]; exact mul_ne_zero (aux_sym_5479 a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      aux_sym_2778 _ fun x a _ => a u h⟩, fun o => ⟨c o, aux_sym_2778 _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, eval_eq_lem_132]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change aux_sym_1403 _ _ = 0
              rw [h₀, prod_eq_of_complex_lem_3]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := aux_sym_226 (M := M) l aux_sym_8407 hT fun o => mul_ne_zero (aux_ne_zero_lem_866 (τ o))
              (aux_sym_5479 this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← aux_lem_5346 hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change aux_sym_1403 _ _ = _; rw [hι, aux_eq_lem_2507, finsupp_eq_lem_18, pow_one])
        rw [map_mul, eval_X, eval_eq_lem_132] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left aux_sym_3129
    refine ⟨T, hT, aux_lem_29024 (aux_lem_7989 dg par) (aux_lem_7253 ⟨y (i₀ c) ^ N, pow_ne_zero _ aux_sym_3129, funext fun i => ?_⟩)⟩
    have := aux_sym_8121 (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (aux_sym_6129 c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← aux_sym_5416, dg])
    simp only [aux_eq_lem_2507, finsupp_eq_lem_18, pow_one, aux_eq_lem_2940] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, aux_sym_8790]
    refine (eq_of_complex_lem_632 _ _ _).trans ?_
    rw [eq_of_complex_lem_447, sum_eq_lem_514]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', sumDef_207 𝔲 β β' → aux_sym_1403 (co M T') β * aux_sym_1403 (co M T) β' = aux_sym_1403 (co M T') β' * aux_sym_1403 (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := aux_sym_10162 (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, aux_sym_176 α (co M T') (j i) = ρ ^ e * ∏ i, aux_sym_176 α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (aux_sym_1403 (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (aux_lem_28150 (by simp))
    obtain ⟨w, hw, aux_sym_8790⟩ := aux_sym_1516 (aux_sym_4202 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← prod_eq_of_complex_lem_3]
        rw [div_eq_div_iff (aux_sym_5479 hc _) (aux_sym_5479 hc _)]
        exact cr _ _ (aux_sym_7912.2 fun v aux_sym_6589 => by rw [sum_eq_lem_514, sum_eq_lem_514, aux_eq_lem_2537, aux_eq_lem_2537, h v aux_sym_6589])
    obtain ⟨a, S, m, e2⟩ := complex_eq_of_submodule_lem hw
    obtain ⟨m', aux_sym_7858⟩ := aux_eq_lem_15581 l aux_sym_8407 hT (aux_lem_6210 aux_sym_4960 m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, aux_ne_zero_lem_866 a, funext fun k => by
      rw [e1, Pi.smul_apply, aux_sym_7858, aux_sym_8790, e2, aux_lem_32162, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (aux_lem_8873 l aux_sym_4960 hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine aux_lem_29024 ?_ (aux_lem_7989 dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (aux_lem_8873 l aux_sym_4960 hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, aux_ne_zero_lem_866 (aux_decl_439 (α (i₀ c)) S), funext fun i =>
      (aux_eq_lem_8435 l aux_sym_8407 hT (aux_lem_6210 aux_sym_4960 m) (α i)).trans (by rw [eq_of_complex_lem_344 (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp
end aux_sym_2832.C

namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_3620 (Le)
variable {g r : ℕ}
theorem aux_sym_7318 (l : aux_sym_3875) : AuxNs893.auxDef_5043 := by
  intro g r 𝔲 c sp
  have fix : ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → ∀ A ∈ aux_decl_215 g 𝔲, aux_sym_345 γ.1 * A * aux_sym_345 γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.aux_sym_1008 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.fld_164 g r).1 ℚ).1 _).1 ((l.fld_164 g r).2.2.1 γ hγ).1
    have := (((l.fld_164 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [aux_sym_2941])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← aux_sym_2869, mul_inv_cancel, show aux_sym_345 (1 : aux_sym_5458 (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [aux_sym_6869]
  obtain ⟨γ₀, h0, hc⟩ := aux_sym_6390.aux_lem_23249 (aux_sym_6390.aux_lem_15651 (g := g) l.aux_sym_1008 sp)
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have aux_sym_10648 := aux_le_lem_8661 l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (aux_decl_215 g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((aux_decl_215 g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (aux_sym_10648 hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (aux_sym_10648 hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : aux_decl_215 g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := aux_decl_215 g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
theorem number_field_le_of_finset_lem (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hg : aux_sym_8606 g M c 𝒯)
    {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) {R : ℕ} (hB : aux_sym_3620.aux_sym_6058 R) (hr : r ≤ R) (sp : AuxNs4273 𝔲 R) :
    ∃ n : ℕ, n ≤ aux_sym_3620.E 3 R ∧ ∀ p ∈ aux_sym_10858 g r, ∃ T ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p, AuxStruct196 M 𝔲 T ∧
      ∀ (k : AuxStruct297) [NumberField k], aux_sym_7288.aux_sym_9820 M ∈ k → (∀ i, aux_sym_638 (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (aux_sym_638 (aux_sym_2832.co M T) i)) ∧ (aux_sym_8668 k (aux_sym_638 (aux_sym_2832.co M T))).ncard ≤ n := by
  classical
  have hu : aux_sym_9860 𝔲 := D.symm
  have aux_sym_9404 := b.aux_sym_9596 g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := finset_exists_lem_17 hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ aux_sym_9204 ℂ 𝔲, ∀ m', aux_sym_5202 S (some m') = ∑ m : s, aux_sym_5202 S (some m.1) * aux_sym_7848 (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', aux_sym_7848 (∑ m : s, aux_sym_7848 A m.1 • e m).1 m' = ∑ m : s, aux_sym_7848 A m.1 * aux_sym_7848 (e m).1 m' := fun m' => by
        simp [aux_sym_7848, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, aux_sym_7848 A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, aux_sym_7848 (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [complex_eq_lem_292]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [aux_sym_5202]
    | add x y _ _ a b => simp only [aux_eq_lem_5350, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [eq_of_complex_lem_713, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × aux_sym_9930 r, (aux_sym_7848 (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : aux_sym_6554 r => Polynomial.nthRootsFinset q (1 : ℂ)
  have r2 : Le 1 (aux_sym_3620.E 2 R) (r * r) := (Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 2 hr)).mul (Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 2 hr))
  have aux_sym_1323 : Le 4 (aux_sym_3620.E 2 R) q := Le.aux_sym_224 (Finset.prod_le_pow_card _ _ (aux_sym_3620.E 2 R) fun x _ =>
    aux_sym_6390.le_of_finset_lem_50 hB hr sp hs.1 (e x.1) x.1 ((congrFun (he x.1) x.1).trans (Pi.single_eq_same _ _))
      (fun a c => (congrFun (he x.1) a).trans (Pi.single_eq_of_ne c _)) x.2)
    ((Le.aux_decl_256 le_rfl).pow (Le.aux_sym_224 (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe]
      exact Nat.mul_le_mul ((Finset.card_le_univ s).trans (aux_sym_6390.card_le_lem_64 r)) (aux_sym_6390.card_le_lem_64 r)) (r2.mul r2)))
  refine ⟨Ω.card, aux_sym_3620.aux_sym_302 hB (Le.aux_sym_224 ((Fintype.card_piFinset _).trans_le (Finset.prod_le_pow_card _ _ q fun _ _ =>
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots q 1)))
      (aux_sym_1323.pow (Le.aux_sym_224 (aux_sym_6390.card_le_lem_201 r) (r2.add Le.aux_sym_373)).mono).mono), fun p hp => ?_⟩
  choose cc hc using (aux_sym_9404.off p hp).2
  let t : s → ℂ := fun m => Complex.log (aux_sym_2832.co M p (none, cc none) / aux_sym_2832.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : aux_sym_3628 r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ aux_sym_9204 ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ aux_sym_10858 g r, aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T = _ := fun T h => (((l.fld_1691 g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have aux_sym_4469 : p + aux_sym_161 g S ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have aux_sym_1104 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : aux_sym_2832.co M (p + aux_sym_161 g S) (none, cc none) ≠ 0 := by
    rw [aux_eq_lem_13636 l b.hB1 M hu hp hS, aux_eq_zero_lem_655, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, aux_sym_2832.co M (p + aux_sym_161 g S) (some m, cc (some m)) = aux_sym_2832.co M (p + aux_sym_161 g S) (none, cc none) := fun m hm => by
    have : aux_sym_5202 S (some m) = t ⟨m, hm⟩ := by
      have : aux_sym_5202 S (some m) = ∑ a : s, t a * aux_sym_5202 ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, aux_sym_5202, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, complex_eq_lem_292, show ∀ a : s, aux_sym_7848 (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [aux_eq_lem_13636 l b.hB1 M hu hp hS, aux_eq_lem_13636 l b.hB1 M hu hp hS, aux_eq_zero_lem_655, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ aux_sym_1104,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, aux_sym_4469, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := aux_sym_4469.1
  generalize p + aux_sym_161 g S = T at n0 n1 hk hT ⊢
  have sub : aux_sym_8668 k (aux_sym_638 (aux_sym_2832.co M T)) ⊆ (fun ω : aux_sym_6554 r → ℂ => aux_sym_638 fun i : aux_sym_3063 g r M => aux_sym_2832.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, aux_sym_4629⟩ := b.aux_sym_1388 g r M hg.aux_sym_5190.1 hg.aux_sym_7594 σ (hσ _ (by rw [aux_sym_9078.aux_sym_9820, aux_eq_lem_630 hg.aux_sym_5190.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' aux_sym_4629.2.1).1 (of_complex_lem_926 (D.aux_sym_82 hT)
      ((eq_of_ring_hom_complex_lem_67 (of_ring_hom_complex_lem_41 D aux_sym_4629)).trans (funext fun i => hσ _ (hk i))))
    have e2 := eq_of_ring_hom_complex_lem_67 aux_sym_4629
    rw [e1, eq_of_complex_lem_200 (((aux_sym_9404.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (aux_eq_lem_13636 l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (aux_sym_5202 S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [aux_eq_zero_lem_655, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (aux_sym_5202 S' (some m.1) * aux_sym_7848 (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [aux_sym_638, n1 _ m.2, aux_eq_zero_lem_655, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (aux_sym_7848 (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × aux_sym_9930 r => (aux_sym_7848 (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : aux_sym_5202 S' (some m.1) = 2 * n := mul_left_cancel₀ aux_sym_1104 (by linear_combination hn)
      have d : ((aux_sym_7848 (e m).1 m' : ℚ) : ℂ) * (aux_sym_7848 (e m).1 m').den = (aux_sym_7848 (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (aux_sym_7848 (e m).1 m')
      exact ⟨n * w * (aux_sym_7848 (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * aux_sym_5202 S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (aux_sym_638 (aux_sym_2832.co M T) i) := (G.f.fld_2850 k.toSubfield (aux_sym_9078.aux_sym_6397.of_subfield_complex_lem_3 _ fun a h => aux_sym_9078.aux_sym_6397.of_complex_lem_325 k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
theorem aux_lem_26770 (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (aux_sym_7426 : AuxNs893.auxDef_9242) : AuxNs893.numberFieldDef_223 := fun g M lv r 𝔲 D R aux_sym_8806 p hp => by
  obtain ⟨hB, -, hr, -⟩ := aux_sym_8806.1.aux_sym_7269 lv
  obtain ⟨n, n1, h⟩ := number_field_le_of_finset_lem G l b (aux_sym_7426 g M lv).good D hB hr aux_sym_8806.2.2.2
  obtain ⟨T, h1, h2, h3⟩ := h p hp
  exact ⟨T, h1, h2, fun k _ a b => ⟨(h3 k a b).1, (h3 k a b).2.trans (aux_sym_3620.up n1)⟩⟩
end aux_sym_2832.aux_sym_7288
