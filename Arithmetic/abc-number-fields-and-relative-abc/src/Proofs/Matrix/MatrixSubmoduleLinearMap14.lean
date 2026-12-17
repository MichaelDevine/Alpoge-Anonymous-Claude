module

public import Proofs.Measure.MeasurePolyFilter
public import Proofs.General.AuxModule21

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1007
open aux_sym_10033 aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def aux_sym_241 (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem aux_iff_lem_1499 {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ aux_sym_241 A := Iff.rfl
theorem aux_lem_11169 {A B : M.Sub Unit} (h : A ≤ B) : aux_sym_241 A ≤ aux_sym_241 B := fun _ hw => h hw

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def aux_sym_8814 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def aux_sym_3308 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem aux_eq_zero_lem_745 {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem aux_sym_3034 {e : ℕ} (f : Fin e → M.W) : aux_sym_47 M.W (ev K e) f () = ∑ i, f i := by simp [aux_sym_9294, ev]

theorem sum_eq_lem_302 {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem sum_lt_lem_35 {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    aux_sym_47 M.W (aux_sym_3308 K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by simp [aux_sym_9294, aux_sym_3308]

private theorem sum_lt_lem_33 {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  have : ∀ k, ∑ i ∈ Finset.range k, i.choose j = k.choose (j + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  rw [← this, Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem aux_eq_lem_963 {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (aux_sym_47 M.W (aux_sym_3308 K e) f) = co (j + 1) f := by
  simp only [co, sum_lt_lem_35, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_lt_lem_33 (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem eq_zero_of_sum_lem_2 {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : aux_sym_47 M.W (aux_sym_3308 K e) f = 0) : f = 0 := by
  have tail : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ k then f k else 0) = 0 := fun n => by
    cases n with
    | zero => simpa using h₀
    | succ n =>
      rcases lt_or_ge n e with hn | hn
      · exact (sum_lt_lem_35 f ⟨n, hn⟩).symm.trans (congrFun h _)
      · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by have := k.2; omega)
  funext i
  have : ∑ k : Fin (e + 1), (if (i : ℕ) ≤ k then f k else 0) =
      f i + ∑ k : Fin (e + 1), (if (i : ℕ) + 1 ≤ k then f k else 0) := by
    rw [← Fintype.sum_ite_eq i f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with hk | rfl | hk
    · simp [hk.ne, hk.le, Nat.succ_le_of_lt hk]
    · simp
    · have : (k : ℕ) < i := hk
      rw [ite_eq_right (by omega), ite_eq_right hk.ne', ite_eq_right (by omega), add_zero]
  rwa [tail, tail, add_zero, eq_comm] at this

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def aux_sym_4509 (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  aux_sym_3244 (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (aux_sym_3244 fun j : Fin e => P (l - j)).aux_sym_254 (aux_sym_8814 K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (aux_sym_4509 A A' P e l).map (ev K e)

variable {A A' P}
theorem aux_lem_28943 {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (aux_sym_4509 A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ aux_sym_241 (A i) ∧ f i ∈ aux_sym_241 (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ aux_sym_241 (P (l - j)) := by
  refine and_congr (aux_iff_lem_857 _ _) ((aux_iff_lem_857 _ _).trans ⟨fun h j => ?_, fun h j => h j⟩)
  rcases lt_or_ge j e with hj | hj
  · exact h ⟨j, hj⟩
  · rw [aux_eq_zero_lem_745 hj]; exact zero_mem _

theorem sum_iff_lem_23 {e : ℕ} {l : ℤ} {y : M.W} : y ∈ aux_sym_241 (Val A A' P e l) ↔ ∃ f ∈ (aux_sym_4509 A A' P e l).1, ∑ i, f i = y :=
  ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (aux_sym_3034 f).symm.trans (congrFun h ())⟩,
    fun ⟨f, hf, h⟩ => ⟨f, hf, funext fun _ => (aux_sym_3034 f).trans h⟩⟩

theorem aux_le_lem_6411 (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := fun y hy => by
  obtain ⟨f, hf, h⟩ := sum_iff_lem_23.1 (aux_iff_lem_1499.1 hy)
  have := (aux_lem_28943.1 hf).2 0
  rwa [sum_eq_lem_302, h, Nat.cast_zero, sub_zero] at this

theorem aux_eq_lem_8573 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : aux_sym_4509 A A' P e l = ⊥ :=
  le_bot_iff.1 fun f hf => funext fun i => by
    have : (fun _ => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (aux_lem_28943.1 hf).1 i
    rw [h i i.2] at this
    exact congrFun this ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem mem_of_sum_lem_14 {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (aux_sym_4509 A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    aux_sym_47 M.W (aux_sym_3308 K e) f ∈ (aux_sym_4509 A A' P e (l - 1)).1 := by
  obtain ⟨h₁, h₂⟩ := aux_lem_28943.1 hf
  refine aux_lem_28943.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · have : aux_sym_47 M.W (aux_sym_3308 K e) f i = -∑ k : Fin (e + 1), if (i : ℕ) < k then 0 else f k := by
      rw [eq_neg_iff_add_eq_zero, sum_lt_lem_35, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> simp).trans h₀
    rw [this]
    refine neg_mem (sum_mem fun k _ => ?_)
    split_ifs with hk
    exacts [zero_mem _, aux_lem_11169 (hA (not_lt.1 hk)) (h₁ k).1]
  · rw [sum_lt_lem_35]
    refine sum_mem fun k _ => ?_
    split_ifs with hk
    exacts [aux_lem_11169 (hA' (by omega)) (h₁ k).2, zero_mem _]
  · rw [aux_eq_lem_963, show l - 1 - j = l - (j + 1 : ℕ) by push_cast; ring]
    exact h₂ (j + 1)

theorem aux_le_lem_4209 (e : ℕ) (l : ℤ) :
    aux_sym_6360 (aux_sym_4509 A A' P (e + 1) l) ≤ aux_sym_6360 (Val A A' P (e + 1) l) + aux_sym_6360 (aux_sym_4509 A A' P e (l - 1)) := by
  set Z : M.Sub (Fin (e + 1)) := aux_sym_4509 A A' P (e + 1) l ⊓ AuxStruct26.Sub.aux_sym_254 (ev K (e + 1)) ⊥ with aux_sym_5944
  have zero : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (aux_sym_3034 f).symm.trans (congrFun hf.2 ())
  have ker : Z ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_3308 K e) ⊥ = ⊥ := le_bot_iff.1 fun f hf => eq_zero_of_sum_lem_2 (zero f hf.1) hf.2
  have im : Z.map (aux_sym_3308 K e) ≤ aux_sym_4509 A A' P e (l - 1) := by
    rintro _ ⟨f, hf, rfl⟩
    exact mem_of_sum_lem_14 hA hA' hf.1 (zero f hf)
  rw [eq_of_matrix_lem_354 (ev K (e + 1)), ← aux_sym_5944, eq_of_matrix_lem_354 (aux_sym_3308 K e) Z, ker, aux_eq_zero_lem_1398, add_zero]
  exact add_le_add le_rfl (aux_le_lem_1915 im)

theorem finset_sum_le_lem_97 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    aux_sym_6360 (aux_sym_4509 A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, aux_sym_6360 (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => simp [aux_eq_lem_8573 h, aux_eq_zero_lem_1398]
  | succ t ih =>
    rw [Finset.sum_range_succ', add_comm (∑ s ∈ Finset.range t, _), Nat.sub_zero, Nat.cast_zero, sub_zero]
    refine (aux_le_lem_4209 hA hA' (e + t) l).trans (add_le_add le_rfl ((ih _).trans_eq ?_))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_add_right, show l - 1 - s = l - (s + 1 : ℕ) by push_cast; ring]

end aux_sym_4249.aux_sym_1256.AuxNs1007
