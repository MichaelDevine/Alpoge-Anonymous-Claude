module
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.General.AuxModule21

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1007
open aux_sym_10033 aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def aux_sym_241 (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem aux_iff_lem_1499 {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ aux_sym_241 A := Iff.rfl
theorem aux_lem_11169 {A B : M.Sub Unit} (h : A ≤ B) : aux_sym_241 A ≤ aux_sym_241 B := fun _ hx => h hx

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def aux_sym_8814 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def aux_sym_3308 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem aux_eq_zero_lem_745 {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem aux_sym_3034 {e : ℕ} (f : Fin e → M.W) : aux_sym_47 M.W (ev K e) f () = ∑ i, f i := by
  simp [aux_sym_9294, ev]

theorem sum_eq_lem_302 {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem sum_lt_lem_35 {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    aux_sym_47 M.W (aux_sym_3308 K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by
  simp only [aux_sym_9294, aux_sym_3308]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

private theorem sum_lt_lem_33 {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h2 : ∑ x ∈ Finset.range m, (if k + x < k then (k + x).choose j else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [Finset.sum_range_add, h2, add_zero, Finset.sum_congr rfl fun i hi =>
    (by simp [Finset.mem_range.1 hi] : (if i < k then i.choose j else 0) = i.choose j)]
  clear hk h2
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

theorem aux_eq_lem_963 {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (aux_sym_47 M.W (aux_sym_3308 K e) f) = co (j + 1) f := by
  simp only [co, sum_lt_lem_35, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_lt_lem_33 (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem eq_zero_of_sum_lem_2 {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : aux_sym_47 M.W (aux_sym_3308 K e) f = 0) : f = 0 := by
  have S : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ (k : ℕ) then f k else 0) = 0 := by
    rintro (_ | m)
    · simpa using h₀
    · by_cases hm : m < e
      · have := congrFun h ⟨m, hm⟩
        rw [sum_lt_lem_35] at this
        simpa only [Nat.add_one_le_iff, Pi.zero_apply] using this
      · exact Finset.sum_eq_zero fun k _ => by simp; omega
  funext i
  have := (S i).trans (S (i + 1)).symm
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at this
  · simpa using this
  · intro k _ hk
    have : (k : ℕ) ≠ i := fun e => hk (Fin.ext e)
    split_ifs <;> first | omega | simp
  · simp

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def aux_sym_4509 (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  aux_sym_3244 (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (aux_sym_3244 fun j : Fin e => P (l - j)).aux_sym_254 (aux_sym_8814 K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (aux_sym_4509 A A' P e l).map (ev K e)

variable {A A' P}
theorem aux_lem_28943 {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (aux_sym_4509 A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ aux_sym_241 (A i) ∧ f i ∈ aux_sym_241 (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ aux_sym_241 (P (l - j)) := by
  change f ∈ (aux_sym_3244 _).1 ∧ aux_sym_47 M.W (aux_sym_8814 K e) f ∈ (aux_sym_3244 _).1 ↔ _
  rw [aux_iff_lem_857, aux_iff_lem_857]
  refine and_congr Iff.rfl ⟨fun h j => ?_, fun h j => h j⟩
  by_cases hj : j < e
  · exact h ⟨j, hj⟩
  · rw [aux_eq_zero_lem_745 (not_lt.1 hj)]
    exact zero_mem _

theorem sum_iff_lem_23 {e : ℕ} {l : ℤ} {y : M.W} : y ∈ aux_sym_241 (Val A A' P e l) ↔ ∃ f ∈ (aux_sym_4509 A A' P e l).1, ∑ i, f i = y := by
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, (aux_sym_3034 f).symm.trans (congrFun h ())⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, funext fun _ => aux_sym_3034 f⟩

theorem aux_le_lem_6411 (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := by
  rintro _ ⟨f, hf, rfl⟩
  have := (aux_lem_28943.1 hf).2 0
  rw [sum_eq_lem_302, Nat.cast_zero, sub_zero] at this
  rw [aux_iff_lem_1499, aux_sym_3034]
  exact this

theorem aux_eq_lem_8573 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : aux_sym_4509 A A' P e l = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (funext fun i => ?_)
  have : (fun _ : Unit => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (aux_lem_28943.1 hf).1 i
  rw [h i i.2] at this
  exact congrFun ((Submodule.mem_bot K).1 this) ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem mem_of_sum_lem_14 {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (aux_sym_4509 A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    aux_sym_47 M.W (aux_sym_3308 K e) f ∈ (aux_sym_4509 A A' P e (l - 1)).1 := by
  have hf' := aux_lem_28943.1 hf
  refine aux_lem_28943.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  ·
    have hs : aux_sym_47 M.W (aux_sym_3308 K e) f i = -∑ k : Fin (e + 1), if (k : ℕ) ≤ i then f k else 0 := by
      rw [sum_lt_lem_35, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> first | omega | simp).trans h₀
    rw [hs]
    refine neg_mem (Submodule.sum_mem _ fun k _ => ?_)
    split_ifs with hk
    · exact aux_lem_11169 (hA hk) (hf'.1 k).1
    · exact zero_mem _
  · rw [sum_lt_lem_35]
    refine Submodule.sum_mem _ fun k _ => ?_
    split_ifs with hk
    · exact aux_lem_11169 (hA' (by omega)) (hf'.1 k).2
    · exact zero_mem _
  · rw [aux_eq_lem_963, show l - 1 - (j : ℤ) = l - ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    exact hf'.2 (j + 1)

theorem aux_le_lem_4209 (e : ℕ) (l : ℤ) :
    aux_sym_6360 (aux_sym_4509 A A' P (e + 1) l) ≤ aux_sym_6360 (Val A A' P (e + 1) l) + aux_sym_6360 (aux_sym_4509 A A' P e (l - 1)) := by
  set S := aux_sym_4509 A A' P (e + 1) l
  set Z := S ⊓ AuxStruct26.Sub.aux_sym_254 (ev K (e + 1)) ⊥
  have h0 : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (aux_sym_3034 f).symm.trans (congrFun ((Submodule.mem_bot K).1 hf.2) ())
  have aux_sym_5944 : Z ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_3308 K e) ⊥ = ⊥ :=
    eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (eq_zero_of_sum_lem_2 (h0 f hf.1) ((Submodule.mem_bot K).1 hf.2))
  rw [eq_of_matrix_lem_354 (ev K (e + 1)) S, eq_of_matrix_lem_354 (aux_sym_3308 K e) Z, aux_sym_5944, aux_eq_zero_lem_1398, add_zero]
  refine add_le_add le_rfl (aux_le_lem_1915 ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact mem_of_sum_lem_14 hA hA' hf.1 (h0 f hf)

theorem finset_sum_le_lem_97 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    aux_sym_6360 (aux_sym_4509 A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, aux_sym_6360 (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => rw [Finset.sum_range_zero, add_zero, aux_eq_lem_8573 h, aux_eq_zero_lem_1398]
  | succ t ih =>
    have key : aux_sym_6360 (aux_sym_4509 A A' P (e + (t + 1)) l) ≤ aux_sym_6360 (Val A A' P (e + (t + 1)) l) + aux_sym_6360 (aux_sym_4509 A A' P (e + t) (l - 1)) :=
      aux_le_lem_4209 hA hA' (e + t) l
    rw [Finset.sum_range_succ']
    have hs : ∀ s ∈ Finset.range t, aux_sym_6360 (Val A A' P (e + (t + 1 - (s + 1))) (l - ((s + 1 : ℕ) : ℤ))) =
        aux_sym_6360 (Val A A' P (e + (t - s)) (l - 1 - s)) := fun s _ => by
      rw [show t + 1 - (s + 1) = t - s by omega, show l - ((s + 1 : ℕ) : ℤ) = l - 1 - s by push_cast; ring]
    rw [Finset.sum_congr rfl hs, Nat.sub_zero, Nat.cast_zero, sub_zero]
    linarith [ih (l - 1)]

end aux_sym_4249.aux_sym_1256.AuxNs1007
