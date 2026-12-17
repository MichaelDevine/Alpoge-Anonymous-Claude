module

public import Proofs.Finset.LogFinsetOption
public import Proofs.Convex.ConvexMeasureIntegralEq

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

theorem aux_lem_16527 (hE : ∀ a ∈ E, 0 < a) : ∃ n e, AuxNs896 E n e := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2 ⟨fun _ => hE _ (by simp), ?_⟩, rfl, ?_⟩
  · exact (E.orderEmbOfFin rfl).strictMono
  · simp

namespace AuxNs896
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : AuxNs896 E n e)
include h

theorem aux_lem_426 {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by simpa [← h.image] using ha

theorem aux_sym_189 (k : Fin (n + 1)) : 0 ≤ e k := h.zero ▸ h.mono.monotone (Fin.zero_le k)

theorem aux_sym_233 (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.aux_lem_426 ha
  exact h.zero ▸ h.mono (Fin.succ_pos α)

theorem aux_le_lem_3 (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.aux_lem_426 ha
  exact h.mono.monotone (Fin.le_last _)

theorem aux_eq_zero_lem_810 (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  cases k using Fin.cases with
  | zero => exact .inl h.zero
  | succ α => exact .inr (h.image ▸ mem_image_of_mem _ (mem_univ α))

theorem sum_eq_lem_900 : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  have h1 := Fin.sum_univ_succ e
  have h2 := Fin.sum_univ_castSucc e
  rw [sum_sub_distrib]
  linarith [h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc fun k => e k * l k.succ, h.zero, Fin.succ_last, hl]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Fin.succ_castSucc]

end AuxNs896

open Classical in
def aux_decl_925 (E : Finset ℝ) (y : ℝ) : Finset (finsetDef_450 E) := {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem aux_mem_lem_246 {y : ℝ} (b : Bool) : .inl b ∈ aux_decl_925 E y := by simp [aux_decl_925]

theorem aux_iff_lem_1366 {y : ℝ} {a : E} : .inr a ∈ aux_decl_925 E y ↔ (a : ℝ) ≤ y := by
  simp only [aux_decl_925, mem_filter, mem_univ, true_and, Sum.inr.injEq, forall_eq']

theorem aux_eq_lem_14046 (hE : ∀ a ∈ E, 0 < a) : aux_sym_1207 E = aux_decl_925 E 0 := by
  ext (b | a)
  · cases b <;> simp [aux_sym_1207, aux_mem_lem_246]
  · simp [aux_sym_1207, aux_iff_lem_1366, hE a a.2]

theorem aux_eq_lem_231 {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = aux_decl_925 E y := by
  ext (b | a)
  · simp [aux_mem_lem_246]
  · simp [aux_iff_lem_1366, hy a a.2]

theorem aux_le_lem_9053 (j : ℕ) : 0 ≤ aux_sym_197 j := Real.sqrt_nonneg _

private theorem aux_sym_1181 {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : AuxNs119) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have h0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, sub_nonneg.2 ((div_le_one h0).2 hy), by positivity, by ring, ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
  · simp

private theorem dist_eq_lem_2 (a b c d : ℝ) : dist (!₂[a, b] : AuxNs119) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq]

private theorem aux_eq_lem_14145 : (0 : AuxNs119) = !₂[0, 0] := by
  ext i
  fin_cases i <;> rfl

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem aux_lem_3354 (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    aux_sym_9435 (fun v : aux_decl_925 E y => finsetDef_206 E j L v) = (L + y * aux_sym_197 j + √(L ^ 2 + (y * aux_sym_197 j) ^ 2)) / 2 := by
  have hy0 : 0 ≤ y * aux_sym_197 j := mul_nonneg (hy.elim ge_of_eq fun h => (hE y h).le) (aux_le_lem_9053 j)
  have h1 : aux_sym_9435 (fun v : aux_decl_925 E y => finsetDef_206 E j L v) = aux_sym_9435 ![0, !₂[0, L], !₂[y * aux_sym_197 j, 0]] := by
    refine le_antisymm (le_of_convex_lem_2 _ _ ?_) (le_of_convex_lem_2 _ _ fun v => subset_convexHull _ _ ?_)
    · rintro ⟨(_ | _) | a, aux_sym_6589⟩
      · exact subset_convexHull _ _ ⟨0, rfl⟩
      · exact subset_convexHull _ _ ⟨1, rfl⟩
      · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 2)
          (aux_sym_1181 (hE a a.2) (aux_iff_lem_1366.1 aux_sym_6589) _)
    · fin_cases v
      · exact ⟨⟨_, aux_mem_lem_246 false⟩, rfl⟩
      · exact ⟨⟨_, aux_mem_lem_246 true⟩, rfl⟩
      · rcases hy with rfl | hy
        · exact ⟨⟨_, aux_mem_lem_246 false⟩, by simpa [finsetDef_206] using aux_eq_lem_14145⟩
        · exact ⟨⟨.inr ⟨y, hy⟩, aux_iff_lem_1366.2 le_rfl⟩, rfl⟩
  rw [h1, dist_eq_lem_13, aux_eq_lem_14145, dist_eq_lem_2, dist_eq_lem_2, dist_eq_lem_2]
  simp only [sub_self, zero_sub, sub_zero, even_two, Even.neg_pow, zero_pow two_ne_zero, zero_add, add_zero]
  rw [Real.sqrt_sq hL, Real.sqrt_sq hy0, add_comm (_ ^ 2)]
  ring

theorem aux_le_lem_626 (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    aux_sym_9435 (fun v : aux_sym_363 E => finsetDef_206 E j L v) ≤ y * aux_sym_197 j := by
  refine (le_of_convex_lem_2 _ ![0, !₂[y * aux_sym_197 j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, aux_sym_6589⟩
    · exact subset_convexHull _ _ ⟨0, rfl⟩
    · simp [aux_sym_363] at aux_sym_6589
    · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1)
        (aux_sym_1181 (hE a a.2) (hy a a.2) _)
  · rw [dist_eq_lem_102, aux_eq_lem_14145, dist_eq_lem_2]
    simpa using Real.sqrt_sq (mul_nonneg hy0 (aux_le_lem_9053 j))

omit hE

def AuxNs4902 (φ : AuxNs2581 (finsetDef_450 E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (finsetDef_450 E), .inl false ∈ S → φ.g S = aux_sym_9435 fun v : S => finsetDef_206 E j L v

namespace AuxNs4902
variable {j} {φ : AuxNs2581 (finsetDef_450 E)} (h : AuxNs4902 φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ} (he : AuxNs896 E n e) (hL : 0 < L)
include h he hL

theorem aux_le_lem_5085 (k : Fin (n + 1)) : L + e k * aux_sym_197 j / 2 ≤ φ.g (aux_decl_925 E (e k)) ∧
    φ.g (aux_decl_925 E (e k)) ≤ L + e k * aux_sym_197 j / 2 + (e (Fin.last n) * aux_sym_197 j) ^ 2 / (4 * L) := by
  rw [h _ (aux_mem_lem_246 _), aux_lem_3354 he.aux_sym_233 j hL.le (he.aux_eq_zero_lem_810 k)]
  have h1 : L ≤ √(L ^ 2 + (e k * aux_sym_197 j) ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (e k * aux_sym_197 j)])
  have h2 := (aux_le_lem_1960 (x := e k * aux_sym_197 j) hL).2
  have h3 : (e k * aux_sym_197 j) ^ 2 / (2 * L) ≤ (e (Fin.last n) * aux_sym_197 j) ^ 2 / (2 * L) := by
    have := he.aux_sym_189 k
    have := aux_le_lem_9053 j
    have := he.mono.monotone (Fin.le_last k)
    gcongr
  have h4 : (e (Fin.last n) * aux_sym_197 j) ^ 2 / (2 * L) = 2 * ((e (Fin.last n) * aux_sym_197 j) ^ 2 / (4 * L)) := by
    field_simp
    ring
  constructor <;> linarith

theorem aux_eq_lem_14046 : φ.g (aux_sym_1207 E) = L := by
  rw [AuxNs1256.aux_eq_lem_14046 he.aux_sym_233, h _ (aux_mem_lem_246 _), aux_lem_3354 he.aux_sym_233 j hL.le (.inl rfl)]
  simp [Real.sqrt_sq hL.le]

theorem aux_le_lem_5690 : φ.g univ ≤ L + e (Fin.last n) * aux_sym_197 j := by
  rw [aux_eq_lem_231 he.aux_le_lem_3, h _ (aux_mem_lem_246 _), aux_lem_3354 he.aux_sym_233 j hL.le (he.aux_eq_zero_lem_810 _)]
  have h0 := mul_nonneg (he.aux_sym_189 (Fin.last n)) (aux_le_lem_9053 j)
  have : √(L ^ 2 + (e (Fin.last n) * aux_sym_197 j) ^ 2) ≤ L + e (Fin.last n) * aux_sym_197 j :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith

omit hL in
theorem aux_le_lem_7051 : φ.g (aux_sym_363 E) ≤ e (Fin.last n) * aux_sym_197 j :=
  (h _ aux_mem_lem_1098).trans_le (aux_le_lem_626 he.aux_sym_233 j (he.aux_sym_189 _) he.aux_le_lem_3)

end AuxNs4902
end aux_sym_4249.AuxNs65.AuxNs1256
