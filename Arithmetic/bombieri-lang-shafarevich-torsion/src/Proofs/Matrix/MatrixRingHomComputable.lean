import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.NumberField.NumberFieldMatrixLinearMapMem
import Proofs.Scheme.SchemeGaloisIntermediateField
import Proofs.Computability.PrimeComputableListExists
import Proofs.Matrix.MatrixMod15

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K

namespace AuxNs402

def aux_sym_92 (b c j : ℕ) : ℕ := c / b ^ j % b

def aux_sym_9440 (g r c j i : ℕ) : ℕ := aux_sym_92 r (aux_sym_92 (r ^ g * r ^ g) c j / r ^ g) i

def aux_sym_9404 (g r c j i : ℕ) : ℕ := aux_sym_92 r (aux_sym_92 (r ^ g * r ^ g) c j % r ^ g) i

def aux_sym_5926 (g t d j i : ℕ) : ℤ := (aux_sym_92 (2 * t + 1) (aux_sym_92 ((2 * t + 1) ^ g) d j) i : ℤ) - t

def aux_sym_8265 (g r l c t d : ℕ) : List (List ℤ) := (List.range g).map fun i => (List.range g).map fun i' =>
  ((List.range l).map fun j => (r * aux_sym_5926 g t d j i + aux_sym_9440 g r c j i) * (r * aux_sym_5926 g t d j i' + aux_sym_9440 g r c j i')).sum

def aux_sym_4502 (g r l c t d : ℕ) : ℤ := ((List.range l).map fun j => ((List.range g).map fun i =>
  (aux_sym_9440 g r c j i + 2 * r * aux_sym_5926 g t d j i) * aux_sym_9404 g r c j i).sum).sum

def aux_decl_54 (ζ : aux_sym_4014) (z : ℤ) : aux_sym_4014 := ζ ^ z.toNat * ζ⁻¹ ^ (-z).toNat

def aux_sym_79 (g : ℕ) (L : List (List ℤ)) : ℕ := ((List.range g).map fun i => (L.getD i []).getD i 0).sum.toNat

def aux_sym_4713 (ζ : aux_sym_4014) (g r l c t : ℕ) (L : List (List ℤ)) : aux_sym_4014 :=
  ((List.range (((2 * t + 1) ^ g) ^ l)).map fun d =>
    if aux_sym_8265 g r l c t d = L then aux_decl_54 ζ (aux_sym_4502 g r l c t d) else 0).sum

def aux_sym_237 (ζ : aux_sym_4014) (g r l N : ℕ) (L : List (List ℤ)) : List (List ℕ × aux_sym_4014) :=
  if aux_sym_79 g L ≤ N then (List.range ((r ^ g * r ^ g) ^ l)).map fun c =>
    ((List.range l).map (aux_sym_92 (r ^ g * r ^ g) c), aux_sym_4713 ζ g r l c (aux_sym_79 g L) L) else []

def aux_sym_1895 (ζ : aux_sym_4014) (g r l N : ℕ) : List (List (List ℕ × aux_sym_4014)) :=
  (List.range ((r ^ g * r ^ g) ^ l)).flatMap fun c => (List.range (((2 * N + 1) ^ g) ^ l)).map fun d =>
    aux_sym_237 ζ g r l N (aux_sym_8265 g r l c N d)

section
attribute [local irreducible] Computable
variable {α : Type} [Primcodable α] {g r l c t d j i : α → ℕ} {L : α → List (List ℤ)}

@[fun_prop] theorem computable_lem_155 (a : Computable r) (b : Computable c) (e : Computable j) :
    Computable fun x => aux_sym_92 (r x) (c x) (j x) := aux_sym_7783.aux_lem_87 (aux_sym_7783.aux_decl_448 b (aux_sym_7783.pow a e)) a

@[fun_prop] theorem computable_lem_500 (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => aux_sym_9440 (g x) (r x) (c x) (j x) (i x) :=
  computable_lem_155 b (aux_sym_7783.aux_decl_448 (computable_lem_155 (aux_sym_7783.mul (aux_sym_7783.pow b a) (aux_sym_7783.pow b a)) e f) (aux_sym_7783.pow b a)) h

@[fun_prop] theorem computable_lem_55 (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => aux_sym_9404 (g x) (r x) (c x) (j x) (i x) :=
  computable_lem_155 b (aux_sym_7783.aux_lem_87 (computable_lem_155 (aux_sym_7783.mul (aux_sym_7783.pow b a) (aux_sym_7783.pow b a)) e f) (aux_sym_7783.pow b a)) h

@[fun_prop] theorem computable_lem_444 (a : Computable g) (b : Computable t) (e : Computable d) (f : Computable j)
    (h : Computable i) : Computable fun x => aux_sym_5926 (g x) (t x) (d x) (j x) (i x) := by
  have k : Computable fun x => 2 * t x + 1 := aux_sym_7783.add (aux_sym_7783.mul (.const 2) b) (.const 1)
  exact aux_sym_7783.aux_decl_640 (aux_sym_7783.natCast (computable_lem_155 k (computable_lem_155 (aux_sym_7783.pow k a) e f) h)) (aux_sym_7783.natCast b)

@[fun_prop] theorem computable_lem_497 (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => aux_sym_8265 (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold aux_sym_8265
  fun_prop

@[fun_prop] theorem computable_lem_867 (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => aux_sym_4502 (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold aux_sym_4502
  fun_prop

@[fun_prop] theorem aux_lem_11040 (a : Computable g) (b : Computable L) :
    Computable fun x => aux_sym_79 (g x) (L x) := by
  unfold aux_sym_79
  fun_prop

variable [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] {ζ : α → aux_sym_4014}

@[fun_prop] theorem computable_lem_778 {z : α → ℤ} (a : Computable ζ) (b : Computable z) :
    Computable fun x => aux_decl_54 (ζ x) (z x) :=
  aux_sym_7783.aux_sym_3692 (aux_sym_7783.aux_lem_15354 a (aux_sym_7783.aux_decl_85 b)) (aux_sym_7783.aux_lem_15354 (aux_sym_7783.aux_sym_4614 a) (aux_sym_7783.aux_decl_85 (aux_sym_7783.computable_lem_314 b)))

@[fun_prop] theorem computable_lem_71 (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (f : Computable c) (h : Computable t) (k : Computable L) :
    Computable fun x => aux_sym_4713 (ζ x) (g x) (r x) (l x) (c x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => aux_sym_8265 (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2 := by fun_prop
  have v : Computable fun y : α × ℕ => aux_decl_54 (ζ y.1) (aux_sym_4502 (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2) := by
    fun_prop
  exact aux_sym_7783.aux_sym_4824 (aux_sym_7783.map (by fun_prop) (aux_sym_7783.aux_lem_591 (aux_sym_7783.aux_eq_lem_7371 u (k.comp .fst)) v (.const 0)))

@[fun_prop] theorem computable_lem_785 (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) (k : Computable L) :
    Computable fun x => aux_sym_237 (ζ x) (g x) (r x) (l x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => (List.range (l y.1)).map (aux_sym_92 (r y.1 ^ g y.1 * r y.1 ^ g y.1) y.2) :=
    aux_sym_7783.map (by fun_prop) (by fun_prop)
  have v : Computable fun y : α × ℕ =>
    aux_sym_4713 (ζ y.1) (g y.1) (r y.1) (l y.1) y.2 (aux_sym_79 (g y.1) (L y.1)) (L y.1) := by fun_prop
  exact aux_sym_7783.aux_lem_591 (aux_sym_7783.aux_sym_5684 (aux_lem_11040 a k) h) (aux_sym_7783.map (by fun_prop) (u.pair v)) (.const [])

theorem computable_lem_254 (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) : Computable fun x => aux_sym_1895 (ζ x) (g x) (r x) (l x) (t x) := by
  have u : Computable fun y : (α × ℕ) × ℕ => aux_sym_237 (ζ y.1.1) (g y.1.1) (r y.1.1) (l y.1.1) (t y.1.1)
    (aux_sym_8265 (g y.1.1) (r y.1.1) (l y.1.1) y.1.2 (t y.1.1) y.2) := by fun_prop
  exact aux_sym_7783.computable_of_list_lem (by fun_prop) (aux_sym_7783.map (by fun_prop) u)

end

theorem list_eq_lem_34 {β : Type} {n : ℕ} {f : Fin n → β} {h : ℕ → β} (e : ∀ i : Fin n, h i = f i) :
    (List.range n).map h = List.ofFn f :=
  List.ext_getElem (by simp) fun i a _ => by simpa using e ⟨i, by simpa using a⟩

theorem list_sum_eq_lem {β : Type} [AddCommMonoid β] {n : ℕ} {f : Fin n → β} {h : ℕ → β}
    (e : ∀ i : Fin n, h i = f i) : ((List.range n).map h).sum = ∑ i, f i := by
  rw [list_eq_lem_34 e, List.sum_ofFn]

variable {g r l t : ℕ}

def aux_sym (g r l : ℕ) : Fin ((r ^ g * r ^ g) ^ l) ≃ (Fin l → aux_sym_6119 (Fin g) r) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (aux_sym_9982 g r).symm)

theorem aux_eq_lem_605 (c : Fin ((r ^ g * r ^ g) ^ l)) (j : Fin l) :
    aux_sym_92 (r ^ g * r ^ g) c j = aux_sym_9982 g r (aux_sym g r l c j) ∧
      ∀ i : Fin g, aux_sym_9440 g r c j i = (aux_sym g r l c j).1 i ∧ aux_sym_9404 g r c j i = (aux_sym g r l c j).2 i := by
  refine ⟨by simp [aux_sym, aux_sym_92], fun i => ⟨rfl, rfl⟩⟩

def aux_sym_2110 (g t l : ℕ) (d : Fin (((2 * t + 1) ^ g) ^ l)) (j : Fin l) (i : Fin g) : ℤ := aux_sym_5926 g t d j i

def aux_sym_3409 (g l : ℕ) (t : ℤ) : Finset (Fin l → Fin g → ℤ) :=
  Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g => Finset.Icc (-t) t

theorem aux_iff_lem_749 : Function.Injective (aux_sym_2110 g t l) ∧ ∀ f, f ∈ aux_sym_3409 g l t ↔ ∃ d, aux_sym_2110 g t l d = f := by
  let E : Fin (((2 * t + 1) ^ g) ^ l) ≃ (Fin l → Fin g → Fin (2 * t + 1)) :=
    finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm)
  have e (d j i) : aux_sym_2110 g t l d j i = (E d j i : ℤ) - t := rfl
  refine ⟨fun d d' h => E.injective (funext fun j => funext fun i => Fin.ext ?_), fun f => ⟨fun m => ?_, ?_⟩⟩
  · have := congrFun (congrFun h j) i
    rw [e, e] at this
    omega
  · simp only [aux_sym_3409, Fintype.mem_piFinset, Finset.mem_Icc] at m
    refine ⟨E.symm fun j i => ⟨(f j i + t).toNat, by have := m j i; omega⟩, funext fun j => funext fun i => ?_⟩
    rw [e, E.apply_symm_apply]
    have := m j i
    dsimp only
    omega
  · rintro ⟨d, rfl⟩
    simp only [aux_sym_3409, Fintype.mem_piFinset, Finset.mem_Icc, e]
    intro j i
    have := (E d j i).2
    omega

def aux_decl_389 (M : Fin g → Fin g → ℤ) : List (List ℤ) := List.ofFn fun i => List.ofFn (M i)

theorem aux_injective_lem_141 : Function.Injective (aux_decl_389 (g := g)) := fun _ _ h =>
  funext fun i => List.ofFn_injective (congrFun (List.ofFn_injective h) i)

theorem sum_eq_lem_830 (M : Fin g → Fin g → ℤ) : aux_sym_79 g (aux_decl_389 M) = (∑ i, M i i).toNat :=
  congrArg Int.toNat (list_sum_eq_lem fun i => by simp [aux_decl_389])

theorem aux_eq_lem_1668 (c : Fin ((r ^ g * r ^ g) ^ l)) (d : Fin (((2 * t + 1) ^ g) ^ l)) :
    aux_sym_8265 g r l c t d = aux_decl_389 (aux_decl_156 (aux_sym g r l c) (aux_sym_2110 g t l d)) :=
  list_eq_lem_34 fun i => list_eq_lem_34 fun i' => list_sum_eq_lem fun j => by
    rw [((aux_eq_lem_605 c j).2 i).1, ((aux_eq_lem_605 c j).2 i').1]
    rfl

variable {k : Type} [Field k] (e : aux_sym_4014 →+* k) (ζ : aux_sym_4014)

theorem aux_sym_8268 (z : ℤ) : e (aux_decl_54 ζ z) = e ζ ^ z := by
  rw [aux_decl_54, map_mul, map_pow, map_pow, map_inv₀]
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp

theorem aux_eq_lem_9865 (c : Fin ((r ^ g * r ^ g) ^ l)) {M : Fin g → Fin g → ℤ} (h : ∑ i, M i i = t) :
    e (aux_sym_4713 ζ g r l c t (aux_decl_389 M)) = row (aux_sym g r l c) (e ζ) M := by
  rw [row, h, Finset.sum_filter, aux_sym_4713, list_sum_eq_lem (f := fun d => _) fun _ => rfl, map_sum]
  refine Finset.sum_bij (fun d _ => aux_sym_2110 g t l d) (fun d _ => (aux_iff_lem_749.2 _).2 ⟨d, rfl⟩)
    (fun _ _ _ _ h => aux_iff_lem_749.1 h) (fun f m => ((aux_iff_lem_749.2 f).1 m).imp fun d h => ⟨Finset.mem_univ _, h⟩)
    fun d _ => ?_
  rw [aux_eq_lem_1668, apply_ite e, map_zero, aux_sym_8268]
  refine if_congr aux_injective_lem_141.eq_iff (congrArg (e ζ ^ ·) ?_) rfl
  exact list_sum_eq_lem fun j => list_sum_eq_lem fun i => by
    rw [((aux_eq_lem_605 c j).2 i).1, ((aux_eq_lem_605 c j).2 i).2]
    rfl

theorem aux_lem_5110 (N : ℕ) (x : List ℕ → k) {M : Fin g → Fin g → ℤ} (h : 0 ≤ ∑ i, M i i) :
    ((aux_sym_237 ζ g r l N (aux_decl_389 M)).map fun t => x t.1 * e t.2).sum = 0 ↔ ((∑ i, M i i).toNat ≤ N →
      ∑ m : Fin l → aux_sym_6119 (Fin g) r, x (List.ofFn fun j => aux_sym_9982 g r (m j)) * row m (e ζ) M = 0) := by
  rw [aux_sym_237, sum_eq_lem_830]
  split_ifs with c
  · rw [List.map_map, ← (aux_sym g r l).sum_comp, imp_iff_right c]
    refine Eq.congr_left (list_sum_eq_lem fun c => ?_)
    rw [← aux_eq_lem_9865 e ζ c (Int.toNat_of_nonneg h).symm, ← list_eq_lem_34 fun j => (aux_eq_lem_605 c j).1]
    rfl
  · simp [c]

theorem sum_le_lem_39 (m : Fin l → aux_sym_6119 (Fin g) r) (f : Fin l → Fin g → ℤ) : 0 ≤ ∑ i, aux_decl_156 m f i i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end AuxNs402

open AuxNs402 in
theorem ring_hom_computable_iff_lem [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] :
    ∃ A : (aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × aux_sym_4014)), Computable A ∧
      ∀ (ζ : aux_sym_4014) (g r l N : ℕ) (k : Type) [Field k] (e : aux_sym_4014 →+* k) (x : List ℕ → k),
        (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → aux_sym_6119 (Fin g) r, x (List.ofFn fun j => aux_sym_9982 g r (m j)) * row m (e ζ) M = 0 := by
  refine ⟨fun p => aux_sym_1895 p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2, computable_lem_254 (aux_sym_7783.aux_decl_90 .fst) (aux_sym_7783.aux_decl_90 (aux_sym_7783.snd .fst))
    (aux_sym_7783.snd (aux_sym_7783.snd .fst)) (aux_sym_7783.aux_decl_90 .snd) (aux_sym_7783.snd .snd), fun ζ g r l N k _ e x => ?_⟩
  simp only [aux_sym_1895, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨fun h M b => ?_, ?_⟩
  · by_contra n
    obtain ⟨m, -, n'⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    obtain ⟨f, u, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul n')
    obtain ⟨u, rfl⟩ := Finset.mem_filter.1 u
    obtain ⟨c, rfl⟩ := (aux_sym g r l).surjective m
    obtain ⟨d, rfl⟩ := ((aux_iff_lem_749 (t := N)).2 f).1 (by
      simp only [aux_sym_3409, Fintype.mem_piFinset, Finset.mem_Icc] at u ⊢
      intro j i
      have := u j i
      omega)
    exact n ((aux_lem_5110 e ζ N x (sum_le_lem_39 _ _)).1 (h _ ⟨c, c.2, d, d.2, by rw [aux_eq_lem_1668]⟩) b)
  · rintro h _ ⟨c, a, d, b, rfl⟩
    rw [aux_eq_lem_1668 ⟨c, a⟩ ⟨d, b⟩]
    exact (aux_lem_5110 e ζ N x (sum_le_lem_39 _ _)).2 (h _)

end aux_sym_4240.K

end
