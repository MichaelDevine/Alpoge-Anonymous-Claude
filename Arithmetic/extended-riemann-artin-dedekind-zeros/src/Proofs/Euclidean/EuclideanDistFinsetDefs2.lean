module

public import Proofs.Finset.LogFinsetOption2
public import Proofs.Convex.ConvexMeasureIntegralEq2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
open Flat (aux_sym_9435)
variable {E : Finset ℝ}

structure AuxNs896 (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where
  mono : StrictMono e
  zero : e 0 = 0
  image : (univ.image fun α : Fin n => e α.succ) = E

theorem aux_lem_16527 (hE : ∀ a ∈ E, 0 < a) : ∃ n e, AuxNs896 E n e :=
  ⟨E.card, Fin.cons 0 (E.orderEmbOfFin rfl),
    Fin.strictMono_cons.2
      ⟨fun j => hE _ (E.orderEmbOfFin_mem rfl j), (E.orderEmbOfFin rfl).strictMono⟩,
    Fin.cons_zero _ _, by simpa using E.image_orderEmbOfFin_univ rfl⟩

namespace AuxNs896
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : AuxNs896 E n e)
include h

theorem aux_lem_426 {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by
  rw [← h.image] at ha
  simpa using ha

theorem aux_sym_189 (k : Fin (n + 1)) : 0 ≤ e k :=
  h.zero.symm.trans_le (h.mono.monotone (Fin.zero_le _))

theorem aux_sym_233 (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.aux_lem_426 ha
  exact h.zero.symm.trans_lt (h.mono (Fin.succ_pos α))

theorem aux_le_lem_3 (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.aux_lem_426 ha
  exact h.mono.monotone (Fin.le_last _)

theorem aux_eq_zero_lem_810 (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  refine Fin.cases (.inl h.zero) (fun α => .inr ?_) k
  exact h.image ▸ mem_image_of_mem _ (mem_univ α)

theorem sum_eq_lem_900 : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ e, Fin.sum_univ_castSucc e, h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [h.zero, zero_mul, zero_add, Fin.succ_last, hl, mul_zero, add_zero, Fin.succ_castSucc]

end AuxNs896

open Classical in
def aux_decl_925 (E : Finset ℝ) (y : ℝ) : Finset (finsetDef_450 E) :=
  {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem aux_mem_lem_246 {y : ℝ} (b : Bool) : .inl b ∈ aux_decl_925 E y := by
  simp [aux_decl_925]

theorem aux_iff_lem_1366 {y : ℝ} {a : E} : .inr a ∈ aux_decl_925 E y ↔ (a : ℝ) ≤ y := by
  simp only [aux_decl_925, mem_filter, mem_univ, true_and, Sum.inr.injEq]
  exact ⟨fun h => h a rfl, fun h b hb => hb ▸ h⟩

theorem aux_eq_lem_14046 (hE : ∀ a ∈ E, 0 < a) : aux_sym_1207 E = aux_decl_925 E 0 := by
  ext ((_ | _) | a) <;> simp [aux_sym_1207, aux_mem_lem_246, aux_iff_lem_1366, hE]

theorem aux_eq_lem_231 {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = aux_decl_925 E y := by
  ext ((_ | _) | a) <;> simp [aux_mem_lem_246, aux_iff_lem_1366, hy]

theorem aux_le_lem_9053 (j : ℕ) : 0 ≤ aux_sym_197 j := Real.sqrt_nonneg _

private theorem aux_sym_1181 {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : AuxNs119) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have hy0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, by rwa [sub_nonneg, div_le_one hy0], (div_pos ha hy0).le,
    by ring, ?_⟩
  ext i
  fin_cases i <;> simp
  field_simp

private theorem dist_eq_lem_2 (a b c d : ℝ) :
    dist (!₂[a, b] : AuxNs119) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem aux_eq_lem_14145 : (0 : AuxNs119) = !₂[0, 0] := by
  ext i
  fin_cases i <;> simp

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem aux_lem_3354 (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    aux_sym_9435 (fun v : aux_decl_925 E y => finsetDef_206 E j L v) =
      (L + y * aux_sym_197 j + √(L ^ 2 + (y * aux_sym_197 j) ^ 2)) / 2 := by
  have hw : 0 ≤ y * aux_sym_197 j := mul_nonneg (hy.elim (·.ge) fun h => (hE y h).le) (aux_le_lem_9053 j)
  trans aux_sym_9435 ![(0 : AuxNs119), !₂[0, L], !₂[y * aux_sym_197 j, 0]]
  · apply le_antisymm <;> apply le_of_convex_lem_2
    · rintro ⟨(_ | _) | a, aux_sym_6589⟩
      · exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨1, rfl⟩
      · refine segment_subset_convexHull ?_ ?_ (aux_sym_1181 (hE _ a.2) (aux_iff_lem_1366.1 aux_sym_6589) _)
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
    · intro v
      fin_cases v
      · exact subset_convexHull ℝ _ ⟨⟨.inl false, aux_mem_lem_246 _⟩, rfl⟩
      · exact subset_convexHull ℝ _ ⟨⟨.inl true, aux_mem_lem_246 _⟩, rfl⟩
      · rcases hy with rfl | hy
        · refine subset_convexHull ℝ _ ⟨⟨.inl false, aux_mem_lem_246 _⟩, ?_⟩
          simp [finsetDef_206, aux_eq_lem_14145]
        · exact subset_convexHull ℝ _ ⟨⟨.inr ⟨y, hy⟩, aux_iff_lem_1366.2 le_rfl⟩, rfl⟩
  rw [dist_eq_lem_13, aux_eq_lem_14145]
  simp [dist_eq_lem_2, Real.sqrt_sq hL, Real.sqrt_sq hw, abs_of_nonneg hL, abs_of_nonneg hw, add_comm,
    add_left_comm, add_assoc]

theorem aux_le_lem_626 (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    aux_sym_9435 (fun v : aux_sym_363 E => finsetDef_206 E j L v) ≤ y * aux_sym_197 j := by
  refine (le_of_convex_lem_2 _ ![(0 : AuxNs119), !₂[y * aux_sym_197 j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, aux_sym_6589⟩
    · exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · simp [aux_sym_363] at aux_sym_6589
    · refine segment_subset_convexHull ?_ ?_ (aux_sym_1181 (hE _ a.2) (hy _ a.2) _)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [dist_eq_lem_102, aux_eq_lem_14145]
  simp [dist_eq_lem_2, Real.sqrt_sq (mul_nonneg hy0 (aux_le_lem_9053 j))]

omit hE

def AuxNs4902 (φ : AuxNs2581 (finsetDef_450 E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (finsetDef_450 E), .inl false ∈ S → φ.g S = aux_sym_9435 fun v : S => finsetDef_206 E j L v

namespace AuxNs4902
variable {j} {φ : AuxNs2581 (finsetDef_450 E)} (h : AuxNs4902 φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ}
  (he : AuxNs896 E n e) (hL : 0 < L)
include h he hL

theorem aux_le_lem_5085 (k : Fin (n + 1)) : L + e k * aux_sym_197 j / 2 ≤ φ.g (aux_decl_925 E (e k)) ∧
    φ.g (aux_decl_925 E (e k)) ≤ L + e k * aux_sym_197 j / 2 + (e (Fin.last n) * aux_sym_197 j) ^ 2 / (4 * L) := by
  rw [h _ (aux_mem_lem_246 _), aux_lem_3354 he.aux_sym_233 j hL.le (he.aux_eq_zero_lem_810 k)]
  have h1 : L ≤ √(L ^ 2 + (e k * aux_sym_197 j) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 := (aux_le_lem_1960 (x := e k * aux_sym_197 j) hL).2
  have h3 : (e k * aux_sym_197 j) ^ 2 / (2 * L) / 2 ≤ (e (Fin.last n) * aux_sym_197 j) ^ 2 / (4 * L) := by
    rw [div_div, show 2 * L * 2 = 4 * L by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (he.aux_sym_189 k) (aux_le_lem_9053 j))
      (mul_le_mul_of_nonneg_right (he.mono.monotone (Fin.le_last k)) (aux_le_lem_9053 j)) 2) (by linarith)
  constructor <;> linarith

theorem aux_eq_lem_14046 : φ.g (aux_sym_1207 E) = L := by
  rw [AuxNs1256.aux_eq_lem_14046 he.aux_sym_233, h _ (aux_mem_lem_246 _), aux_lem_3354 he.aux_sym_233 j hL.le (.inl rfl),
    zero_mul, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL.le]
  ring

theorem aux_le_lem_5690 : φ.g univ ≤ L + e (Fin.last n) * aux_sym_197 j := by
  have hX := mul_nonneg (he.aux_sym_189 (Fin.last n)) (aux_le_lem_9053 j)
  rw [AuxNs1256.aux_eq_lem_231 he.aux_le_lem_3, h _ (aux_mem_lem_246 _),
    aux_lem_3354 he.aux_sym_233 j hL.le (he.aux_eq_zero_lem_810 _)]
  have : √(L ^ 2 + (e (Fin.last n) * aux_sym_197 j) ^ 2) ≤ L + e (Fin.last n) * aux_sym_197 j :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

omit hL in
theorem aux_le_lem_7051 : φ.g (aux_sym_363 E) ≤ e (Fin.last n) * aux_sym_197 j := by
  rw [h _ aux_mem_lem_1098]
  exact aux_le_lem_626 he.aux_sym_233 j (he.aux_sym_189 _) he.aux_le_lem_3

end AuxNs4902
end aux_sym_4249.AuxNs65.AuxNs1256
