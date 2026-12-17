import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.Matrix.MatrixDetAlgHomEq3
set_option autoImplicit false

open Matrix Equiv
namespace aux_sym_3085.P.aux_sym_9993

theorem aux_sym_303 (hk : aux_sym_7685) {κ : Type} [Fintype κ] {y : κ → Q} (h : ∀ j, y j = 0 ∨ y j ^ 2 = 1) : ht y ≤ 0 :=
  ((hk _ κ (aux_sym_176 0 (1 : Unit → Q)) y).2.2.2.2.2.1 fun j => (h j).imp id fun e => ⟨Fin.elim0, y j, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, e⟩, by simp [aux_sym_176]⟩).trans_eq
    (((hk Unit κ 1 y).2.2.2.2.1 0).trans (by simp))

theorem aux_sym_6674 (hk : aux_sym_7685) {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι Q} {H : ℝ} (H0 : 0 ≤ H) (h : ∀ l, ht (M l) ≤ H) (s : Finset ι) :
    ht (fun σ : Perm ι => ∏ l ∈ s, M l (σ l)) ≤ s.card * H := by
  induction s using Finset.induction_on with
  | empty => exact (aux_sym_303 hk fun _ => .inr (by simp)).trans (by simp)
  | insert a s n ih =>
    simp only [Finset.prod_insert n]
    by_cases z : M a = 0 ∨ (fun σ : Perm ι => ∏ l ∈ s, M l (σ l)) = 0
    · exact (aux_sym_303 hk fun σ => .inl (mul_eq_zero.2 (z.imp (congrFun · _) (congrFun · σ)))).trans (by positivity)
    rw [not_or] at z
    refine ((hk _ _ (aux_sym_4751 (M a) fun σ : Perm ι => ∏ l ∈ s, M l (σ l)) _).2.2.2.2.2.1 fun σ => .inr ⟨(σ a, σ), 1, IsOfFinOrder.one, (one_mul _).symm⟩).trans ?_
    rw [(hk _ _ _ _).2.2.2.1 z.1 z.2, Finset.card_insert_of_notMem n]
    push_cast
    linarith [h a]

end aux_sym_3085.P.aux_sym_9993
open aux_sym_3085 aux_sym_3085.P.aux_sym_9993

theorem aux_sym_3085.P.aux_sym_378 (hk : aux_sym_3085.aux_sym_7685) : aux_sym_3085.aux_sym_556 := by
  intro α ι _ k r hr
  classical
  obtain ⟨G, g1, g2, aux_sym_8244, aux_sym_10718⟩ := aux_lem_30067 r
  refine ⟨G, fun i j => ?_, fun p => ⟨fun h => g2 p h ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun h a => ?_⟩, fun H H0 h i => ?_⟩
  · obtain ⟨c, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (G i j)).2 fun s => congrFun (aux_lem_2095 hr g1 g2 aux_sym_8244 s i) j
    exact e ▸ c.2
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    simp [sum_dotProduct, g1]
  rcases aux_sym_10718 i with z | ⟨o, c, c0, M, m, e⟩
  · exact (aux_sym_303 hk fun j => by cases j <;> simp [aux_sym_62, z]).trans (by positivity)
  refine ((hk _ _ (G i) _).2.2.2.2.2.1 fun j => .inr ⟨j.elim i id, 1, IsOfFinOrder.one, by cases j <;> simp [aux_sym_62, o]⟩).trans ?_
  rw [(hk _ Unit (G i) 1).2.1 _ ⟨c, c0, e⟩]
  refine ((hk _ ι _ 1).2.2.2.2.2.2.2 _).trans ?_
  have h1 := aux_sym_6674 hk (M := M) H0 (fun l => (m l).elim (fun ⟨a, u⟩ => u ▸ h a) fun u => (aux_sym_303 hk fun j => (u j).imp id fun v => by rw [v, one_pow]).trans H0) Finset.univ
  have h2 := aux_sym_303 hk (y := fun p : ι × Perm ι => (of fun j (σ : Perm ι) => if σ i = j then ((Perm.sign σ : ℤ) : Q) else 0) p.1 p.2) fun p => by
    simp only [of_apply]
    split_ifs
    · rcases Int.units_eq_one_or (Perm.sign p.2) with u | u <;> simp [u]
    · exact .inl rfl
  rw [Fintype.card_perm, mul_add]
  rw [Finset.card_univ] at h1
  linarith [log_le_lem_245 (Fintype.card ι)]
