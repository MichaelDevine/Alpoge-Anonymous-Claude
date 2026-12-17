import Proofs.Matrix.MatrixSubmoduleLinearMapLe9
import Proofs.IntermediateField.IntermediateFieldPolyMatrix37

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_8820
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_6671.LT.A
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_78 aux_sym_2003 AuxNs1249)
variable {n N l l₀ : ℕ}

section
variable {L : MatrixSumStruct n} {π : aux_sym_5046 n ℂ} {x : aux_sym_3583 n ℂ}
def AuxStruct245 (L : MatrixSumStruct n) (π : aux_sym_5046 n ℂ) : Prop := ∀ y, Commute π (ad L ℂ y)
def AuxNs3201 (L : MatrixSumStruct n) (W : Submodule ℂ (aux_sym_3583 n ℂ)) : Prop := ∀ x, ∀ y ∈ W, B L x y ∈ W
theorem AuxStruct245.r (h : AuxStruct245 L π) (x y) : π *ᵥ B L x y = B L x (π *ᵥ y) := by rw [complex_eq_lem_416, complex_eq_lem_416, mulVec_mulVec, mulVec_mulVec, (h x).eq]
theorem AuxStruct245.aux_sym_4565 (h : AuxStruct245 L π) (x y) : π *ᵥ B L x y = B L (π *ᵥ x) y := by rw [aux_sym_144 x, mulVec_neg, h.r, ← aux_sym_144]
variable (k : (aux_sym_9261 L ℂ).det ≠ 0)
include k
theorem aux_sym_578 (h : ∀ z, z ⬝ᵥ aux_sym_9261 L ℂ *ᵥ x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero k (funext fun i => (single_one_dotProduct i _).symm.trans (h _))
theorem aux_sym_7449 (h : ∀ z y, B L x (B L z (B L x y)) = 0) : x = 0 := aux_sym_578 k fun z => (trace_eq_lem_82 _ _).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun y => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact (congrArg (B L z) (h z y)).trans (map_zero _)⟩).eq_zero
theorem AuxStruct245.aux_sym_256 (h : AuxStruct245 L π) (e : π * π = 0) : π = 0 := ext_iff_mulVec.2 fun x => (aux_sym_7449 k fun z y => by
  rw [← h.aux_sym_4565 x y, ← h.r, ← h.r, ← h.aux_sym_4565, mulVec_mulVec, e, zero_mulVec]).trans (zero_mulVec x).symm
theorem aux_sym_3763 {W : Submodule ℂ (aux_sym_3583 n ℂ)} (w : AuxNs3201 L W) : ∃ π, AuxStruct245 L π ∧ (∀ x, π *ᵥ x ∈ W) ∧ (∀ y ∈ W, π *ᵥ y = y) ∧
    ∀ y, (∀ z ∈ W, B L y z = 0) → π *ᵥ y = 0 := by
  have o : ∀ {y}, y ∈ (toBilin' (aux_sym_9261 L ℂ)).orthogonal W ↔ ∀ z ∈ W, z ⬝ᵥ aux_sym_9261 L ℂ *ᵥ y = 0 := by
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, toBilin'_apply', implies_true]
  have aux_sym_6212 : AuxNs3201 L ((toBilin' (aux_sym_9261 L ℂ)).orthogonal W) := fun x y m => o.2 fun z u => by
    rw [complex_eq_lem_416, ← neg_eq_zero, ← aux_eq_lem_8861]; exact o.1 m _ (w x z u)
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (aux_sym_9261 L ℂ)) (W := W) fun a b e => by
    rwa [toBilin'_apply', aux_eq_lem_3627, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun x a b => aux_sym_7449 k fun z y => aux_sym_578 k fun v => by
      rw [aux_sym_144 x, mulVec_neg, dotProduct_neg, complex_eq_lem_416, ← aux_eq_lem_8861, ← complex_eq_lem_416, aux_sym_144 _ v]
      exact o.1 b _ (neg_mem (w _ _ (w _ _ (aux_sym_144 x y ▸ neg_mem (w y x a))))))
  have p : ∀ x, LinearMap.toMatrix' (W.projection _ c) *ᵥ x = W.projection _ c x := fun x => LinearMap.toMatrix'_mulVec _ _
  have p1 : ∀ y ∈ W, W.projection _ c y = y := fun y m => Submodule.projection_apply_left c ⟨y, m⟩
  have p2 : ∀ y ∈ (toBilin' (aux_sym_9261 L ℂ)).orthogonal W, W.projection _ c y = 0 := fun y m => Submodule.projection_apply_right c ⟨y, m⟩
  have d : AuxStruct245 L (LinearMap.toMatrix' (W.projection _ c)) := fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl c y
    rw [← mulVec_mulVec, ← mulVec_mulVec, p, p, ← complex_eq_lem_416, ← complex_eq_lem_416, map_add, map_add, map_add, p1 _ u.2, p2 _ v.2, p1 _ (w _ _ u.2),
      p2 _ (aux_sym_6212 _ _ v.2), add_zero, add_zero]
  refine ⟨_, d, fun x => p x ▸ Submodule.projection_apply_mem c x, fun y m => (p y).trans (p1 y m), fun y e => aux_sym_7449 k fun z v => ?_⟩
  rw [← d.aux_sym_4565, d.r, e _ (p _ ▸ Submodule.projection_apply_mem c _)]
end

variable {H : AuxNs4060 N l} {H₀ : AuxNs4060 n l₀} {x x' : aux_sym_3583 N ℂ} {i i' : Fin N} {j j' : Fin n}
abbrev aux_sym_8738 (i : Fin N) : aux_sym_3583 N ℂ := Pi.single i 1
abbrev aux_sym_8497 (H : AuxNs4060 N l) := submoduleDef_96 H ℂ {0}
def aux_decl_274 (H : AuxNs4060 N l) (i : Fin N) : aux_sym_3583 N ℂ →ₗ[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i i).comp (aux_sym_5248 H.L ℂ)
def AuxNs165 (H : AuxNs4060 N l) (ν : Fin l → ℤ) (h : aux_sym_3583 N ℂ) : Prop := h ∈ aux_sym_8497 H ∧ ∀ i, aux_decl_274 H i h = (H.wt i ⬝ᵥ ν : ℤ)
theorem aux_lem_31898 : aux_decl_274 H i x = ad H.L ℂ x i i := rfl
theorem aux_ne_zero_lem_291 : aux_sym_8738 i ≠ 0 := fun e => by simpa using congrFun e i
theorem complex_eq_lem_502 (h : x ∈ aux_sym_8497 H) : ad H.L ℂ x = diagonal (aux_decl_274 H · x) := Matrix.ext fun a b => by
  by_cases e : a = b
  · rw [e, diagonal_apply_eq, aux_lem_31898]
  · rw [diagonal_apply_ne _ e, sum_eq_lem_816 h, diagonal_apply_ne _ e]
theorem aux_sym_422 (h : x ∈ aux_sym_8497 H) (v i) : B H.L x v i = aux_decl_274 H i x * v i := by rw [complex_eq_lem_416, complex_eq_lem_502 h, mulVec_diagonal]
theorem aux_eq_lem_7534 (h : x ∈ aux_sym_8497 H) (i) : B H.L x (aux_sym_8738 i) = aux_decl_274 H i x • aux_sym_8738 i := by rw [complex_eq_lem_416, complex_eq_lem_502 h, aux_sym_10.aux_eq_lem_11262]
theorem eq_of_matrix_lem_849 {R : Type} [CommRing R] (u : Fin l₀ → Rˣ) (V : Matrix (Fin l) (Fin l₀) ℤ) (w) : aux_sym_78 (fun k => aux_sym_78 u (V k)) w = aux_sym_78 u (w ᵥ* V) := by
  simp only [aux_sym_78, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun k _ => aux_sym_10.aux_eq_lem_4168 (fun a => V a k) w (u k))
section
variable (σ : Std H)
include σ
theorem aux_sym_5889 : aux_sym_8465 H ℂ ∧ AuxNs1249 H ℂ := let ⟨c, _, h⟩ := σ.aux_sym_9587; h c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
theorem aux_sym_5284 : (aux_sym_9261 H.L ℂ).det ≠ 0 := (aux_sym_5889 σ).1.aux_sym_9261.ne_zero
theorem aux_lem_11460 (h : x ∈ aux_sym_8497 H) : ∃ t : Fin l → ℂ, ∀ i, aux_decl_274 H i x = ∑ k, H.wt i k * t k :=
  (σ.aux_eq_lem_10311 h).imp fun t e i => by rw [aux_lem_31898, e, aux_sym_92, diagonal_apply_eq]; rfl
theorem aux_eq_zero_lem_2003 (h : x ∈ aux_sym_8497 H) (e : H.wt i = 0) : aux_decl_274 H i x = 0 := by obtain ⟨t, u⟩ := aux_lem_11460 σ h; simp [u, e]
theorem aux_eq_lem_2365 (h : x ∈ aux_sym_8497 H) (e : H.wt i = H.wt i') : aux_decl_274 H i x = aux_decl_274 H i' x := by obtain ⟨t, u⟩ := aux_lem_11460 σ h; simp [u, e]
theorem aux_lem_24452 (h : x ∈ aux_sym_8497 H) (e : H.wt i + H.wt i' = 0) : aux_decl_274 H i' x = -aux_decl_274 H i x := by
  obtain ⟨t, u⟩ := aux_lem_11460 σ h; simp [u, eq_neg_of_add_eq_zero_right e]
theorem aux_exists_lem_4 (ν) : ∃ h, AuxNs165 H ν h := by
  obtain ⟨y, e⟩ := (aux_sym_5889 σ).1.aux_decl_300 (aux_eq_lem_6703 (fun k => (ν k : ℂ)))
  exact ⟨y, fun _ => (aux_sym_5889 σ).1.aux_decl_429 (e ▸ aux_mem_lem_1427 _), fun i => by simp [aux_lem_31898, ← e, aux_sym_92, dotProduct]⟩
theorem aux_decl_305 : ∃ h ∈ aux_sym_8497 H, (∀ a, H.wt a ≠ 0 → aux_decl_274 H a h ≠ 0) ∧ ∀ a b, aux_decl_274 H a h = aux_decl_274 H b h → H.wt a = H.wt b := by
  obtain ⟨h, d, e, m, a, b⟩ := (aux_sym_5889 σ).1.aux_decl_305
  have : ∀ a, aux_decl_274 H a h = d a := fun a => by rw [aux_lem_31898, e, diagonal_apply_eq]
  exact ⟨h, m, fun i u => this i ▸ (a i u).ne_zero, fun i j u => by_contra fun f => (b i j f).ne_zero (by rw [← this, ← this, u, sub_self])⟩
theorem aux_eq_zero_lem_1426 (h : x ∈ aux_sym_8497 H) (e : ∀ i k, H.wt i = Pi.single k 1 → aux_decl_274 H i x = 0) : x = 0 := by
  obtain ⟨t, u⟩ := aux_lem_11460 σ h
  have : ∀ k, t k = 0 := fun k => by obtain ⟨i, f⟩ := σ.base.1 k; simpa [u, f, Pi.single_apply] using e i k f
  exact (aux_sym_5889 σ).1.inj (by simp [complex_eq_lem_502 h, u, this])
theorem aux_eq_zero_lem_194 (h : x ∈ aux_sym_8497 H) (h' : x' ∈ aux_sym_8497 H) : B H.L x x' = 0 := funext fun i => (aux_sym_422 h _ _).trans
  ((em (H.wt i = 0)).elim (fun e => mul_eq_zero_of_left (aux_eq_zero_lem_2003 σ h e) _) fun e => mul_eq_zero_of_right _ (h' i e))
theorem aux_mem_lem_1709 (e : ∀ h ∈ aux_sym_8497 H, B H.L h x = 0) : x ∈ aux_sym_8497 H := fun i f => by
  obtain ⟨h, m, a, -⟩ := aux_decl_305 σ
  exact (mul_eq_zero.1 ((aux_sym_422 m _ _).symm.trans (congrFun (e h m) i))).resolve_left (a i f)
theorem aux_sym_10270 (h : x ∈ aux_sym_8497 H) (e : ∀ i, ∃ z : ℤ, aux_decl_274 H i x = z) : ∃ ν, ∀ i, aux_decl_274 H i x = (H.wt i ⬝ᵥ ν : ℤ) := by
  obtain ⟨t, u⟩ := aux_lem_11460 σ h
  choose s f using σ.base.1
  choose z g using e
  have : ∀ k, t k = z (s k) := fun k => by simpa [u, f, Pi.single_apply] using g (s k)
  exact ⟨z ∘ s, fun i => by simp [u, this, dotProduct]⟩
theorem aux_eq_lem_12124 {ν ν'} (e : ∀ i, H.wt i ⬝ᵥ ν = H.wt i ⬝ᵥ ν') : ν = ν' := funext fun k => by
  obtain ⟨i, f⟩ := σ.base.1 k; simpa [f] using e i
theorem mem_of_submodule_complex_lem_3 {W : Submodule ℂ (aux_sym_3583 N ℂ)} (w : ∀ h ∈ aux_sym_8497 H, ∀ y ∈ W, B H.L h y ∈ W) (m : x ∈ W) (e : x i ≠ 0) (r : H.wt i ≠ 0) :
    aux_sym_8738 i ∈ W := by
  obtain ⟨h, c, -, a⟩ := aux_decl_305 σ
  have k : ∀ s : Finset (Fin N), (fun a => (∏ b ∈ s, (aux_decl_274 H a h - aux_decl_274 H b h)) * x a) ∈ W := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using m
    | insert b s u ih =>
      convert sub_mem (w h c _ ih) (W.smul_mem (aux_decl_274 H b h) ih) using 1
      exact funext fun a => by simp only [Finset.prod_insert u, Pi.sub_apply, aux_sym_422 c, Pi.smul_apply, smul_eq_mul]; ring
  refine (W.smul_mem_iff (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b u => sub_ne_zero.2 fun f =>
    (Finset.mem_erase.1 u).1 (H.one _ _ (a i b f) r).symm : ∏ b ∈ Finset.univ.erase i, (aux_decl_274 H i h - aux_decl_274 H b h) ≠ 0) e)).1 ?_
  convert k (Finset.univ.erase i) using 1
  refine funext fun b => (em (b = i)).elim (fun f => by simp [f]) fun f => ?_
  rw [Finset.prod_eq_zero (f := fun c => aux_decl_274 H b h - aux_decl_274 H c h) (i := b) (by simpa using f) (sub_self _)]; simp [f]
variable {π : aux_sym_5046 N ℂ}
theorem AuxStruct245.aux_decl_388 (h : AuxStruct245 H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ aux_sym_8738 i = 0) : π = 0 := Matrix.ext fun a b => by
  have : π *ᵥ aux_sym_8738 b = 0 := (em (H.wt b = 0)).elim (fun f => by
    have c : π *ᵥ aux_sym_8738 b ∈ aux_sym_8497 H := aux_mem_lem_1709 σ fun y m => by rw [← h.r, aux_eq_zero_lem_194 σ m (aux_mem_lem_393 (S := {0}) f), mulVec_zero]
    refine aux_eq_zero_lem_1426 σ c fun i k g => (smul_eq_zero.1 ?_).resolve_right (aux_ne_zero_lem_291 (i := i))
    rw [← aux_eq_lem_7534 c, ← h.aux_sym_4565, h.r, e i (g ▸ fun z => by simpa using congrFun z k), map_zero]) (e b)
  simpa using congrFun this a
theorem AuxStruct245.aux_sym_139 (h : AuxStruct245 H.L π) (e : H.wt i ≠ 0) : π *ᵥ aux_sym_8738 i = π i i • aux_sym_8738 i := aux_sym_10.aux_sym_139 fun a f => by_contra fun g => by
  obtain ⟨y, m, -, u⟩ := aux_decl_305 σ
  have := congrFun₂ (h y).eq a i
  rw [complex_eq_lem_502 m, mul_diagonal, diagonal_mul, mul_comm] at this
  exact f (H.one _ _ (u _ _ (mul_right_cancel₀ g this)) e).symm
theorem complex_eq_lem_430 {m ν} (c : AuxNs1361 H i i' m ν) (a : AuxNs165 H ν x) : B H.L (aux_sym_8738 i) (aux_sym_8738 i') = ((m : ℂ) / 2) • x :=
  sub_eq_zero.1 ((aux_sym_5889 σ).1.inj (Matrix.ext fun b d => by
    have := congrArg (Int.cast : ℤ → ℂ) (congrFun₂ c.aux_sym_1028 b d)
    rw [aux_sym_6328, complex_eq_lem_416, aux_eq_lem_5927, aux_sym_8511, complex_eq_lem_502 a.1, aux_sym_7816, aux_sym_7816]
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_apply, diagonal_apply, smul_eq_mul, map_apply, a.2, Matrix.zero_apply] at this ⊢
    push_cast at this
    linear_combination this / 2))
theorem eq_of_complex_lem_402 {d : Fin N → ℂ} (h : aux_sym_10576 H.L (diagonal d)) (e : ∀ i, d i ≠ 0) : ∃ u, diagonal d = aux_sym_2003 H u :=
  (aux_sym_10.aux_sym_5469.1 ((aux_sym_5889 σ).2.tor (A := ⊤) h (g' := diagonal fun i => (d i)⁻¹) (by simp [e]) (aux_mem_lem_911 (S := {0}) rfl d) fun _ => trivial)).imp fun _ a => a.2
end

variable (H H₀) in
structure AuxNs1334 (Q : Matrix (Fin N) (Fin n) ℂ) : Prop where
  σ : Std H
  σ₀ : Std H₀
  hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q
  aux_sym_625 : Function.Surjective Q.mulVec
  aux_sym_1814 : ∀ x ∈ aux_sym_8497 H₀, Q *ᵥ x ∈ aux_sym_8497 H
variable (H H₀) in
def aux_sym_9454 (Q : Matrix (Fin N) (Fin n) ℂ) (V : Matrix (Fin l) (Fin l₀) ℤ) : Prop := ∀ i j, Q i j ≠ 0 → H₀.wt j = H.wt i ᵥ* V
variable {Q Q' : Matrix (Fin N) (Fin n) ℂ} {V : Matrix (Fin l) (Fin l₀) ℤ} {y : aux_sym_3583 n ℂ}
theorem aux_sym_9454.aux_decl_262 (w : aux_sym_9454 H H₀ Q V) (e : Q i j ≠ 0) (ν) : H₀.wt j ⬝ᵥ ν = H.wt i ⬝ᵥ V *ᵥ ν := by rw [w i j e, dotProduct_mulVec]
theorem of_complex_lem_714 {d : Fin N → ℂ} {d₀ : Fin n → ℂ} : Q * diagonal d₀ = diagonal d * Q ↔ ∀ i j, Q i j ≠ 0 → d₀ j = d i :=
  ⟨fun h i j e => mul_left_cancel₀ e (by simpa [mul_comm] using congrFun₂ h i j), fun h => Matrix.ext fun i j => by
    by_cases e : Q i j = 0
    · simp [e]
    · simp [h i j e, mul_comm]⟩
theorem eq_of_matrix_complex_lem_289 (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (aux_sym_625 : Function.Surjective Q.mulVec) (m : y ∈ aux_sym_8497 H₀) (σ₀ : Std H₀)
    (r : ∀ a, H₀.wt a ≠ 0 → aux_decl_274 H₀ a y ≠ 0) {d} (e : ad H.L ℂ (Q *ᵥ y) = diagonal d) (z : ∀ i, H.wt i = 0 → d i = 0) (h : x ∈ aux_sym_8497 H) :
    ∃ y ∈ aux_sym_8497 H₀, Q *ᵥ y = x := by
  have k := (of_complex_lem_714 (Q := Q) (d₀ := (aux_decl_274 H₀ · y)) (d := d)).1 (by rw [← e, ← complex_eq_lem_502 m, hm])
  obtain ⟨v, rfl⟩ := aux_sym_625 x
  refine ⟨fun j => if H₀.wt j = 0 then v j else 0, fun j f => if_neg f, funext fun i => ?_⟩
  by_cases f : d i = 0
  · simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_pos (by_contra fun u => r j u ((k i j g).trans f))]
  · rw [h i (mt (z i) f)]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_neg fun u => f ((k i j g).symm.trans (aux_eq_zero_lem_2003 σ₀ m u)), mul_zero]
theorem aux_eq_lem_308 (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (aux_sym_625 : Function.Surjective Q.mulVec) {g : aux_sym_5046 N ℂ} (a : Lie.AuxNs120 H.L g) :
    (∀ x, g * Q * ad H₀.L ℂ x = ad H.L ℂ ((g * Q) *ᵥ x) * (g * Q)) ∧ Function.Surjective (g * Q).mulVec :=
  ⟨fun x => by rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, a.2, mulVec_mulVec, Matrix.mul_assoc], fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := aux_sym_625 w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩⟩
theorem aux_sym_9454.aux_sym_2003 (w : aux_sym_9454 H H₀ Q V) (u : Fin l₀ → ℂˣ) : Q * aux_sym_2003 H₀ u = aux_sym_2003 H (fun k => aux_sym_78 u (V k)) * Q :=
  of_complex_lem_714.2 fun i j e => by rw [eq_of_matrix_lem_849, w i j e]
namespace AuxNs1334
variable (q : AuxNs1334 H H₀ Q)
include q
theorem aux_sym_1028 (x y) : Q *ᵥ B H₀.L x y = B H.L (Q *ᵥ x) (Q *ᵥ y) := by rw [complex_eq_lem_416, complex_eq_lem_416, mulVec_mulVec, q.hm, ← mulVec_mulVec]
theorem aux_sym_6188 (m : y ∈ aux_sym_8497 H₀) (e : Q i j ≠ 0) : aux_decl_274 H₀ j y = aux_decl_274 H i (Q *ᵥ y) :=
  (of_complex_lem_714 (d₀ := (aux_decl_274 H₀ · y)) (d := (aux_decl_274 H · (Q *ᵥ y)))).1 (by rw [← complex_eq_lem_502 m, ← complex_eq_lem_502 (q.aux_sym_1814 y m), q.hm]) i j e
theorem aux_eq_lem_6056 (h : x ∈ aux_sym_8497 H) : ∃ y ∈ aux_sym_8497 H₀, Q *ᵥ y = x :=
  let ⟨y, m, r, _⟩ := aux_decl_305 q.σ₀
  eq_of_matrix_complex_lem_289 q.hm q.aux_sym_625 m q.σ₀ r (complex_eq_lem_502 (q.aux_sym_1814 y m)) (fun _ => aux_eq_zero_lem_2003 q.σ (q.aux_sym_1814 y m)) h
theorem row (i) : ∃ j, Q i j ≠ 0 := by
  obtain ⟨v, e⟩ := q.aux_sym_625 (aux_sym_8738 i)
  by_contra! f
  simpa [mulVec, dotProduct, f] using congrFun e i
theorem aux_eq_lem_5298 (e : Q i j ≠ 0) (e' : Q i' j' ≠ 0) (f : H₀.wt j = H₀.wt j') : H.wt i = H.wt i' := by
  obtain ⟨x, m, -, r⟩ := aux_decl_305 q.σ
  obtain ⟨y, u, rfl⟩ := q.aux_eq_lem_6056 m
  exact r _ _ (by rw [← q.aux_sym_6188 u e, ← q.aux_sym_6188 u e', aux_eq_lem_2365 q.σ₀ u f])
theorem aux_sym_4381 (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : H₀.wt j ≠ 0 := fun g => e (by simpa using q.aux_sym_1814 _ (aux_mem_lem_393 (S := {0}) g) i f)
theorem aux_lem_28430 {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1) (g : ∀ k, Q (s k) (t k) ≠ 0) :
    aux_sym_9454 H H₀ Q (of fun k => H₀.wt (t k)) := fun i j e => funext fun a => Int.cast_injective (α := ℂ) (by
  obtain ⟨y, m, u⟩ := aux_exists_lem_4 q.σ₀ (Pi.single a 1)
  obtain ⟨c, v⟩ := aux_lem_11460 q.σ (q.aux_sym_1814 y m)
  have : ∀ k, c k = H₀.wt (t k) a := fun k => by simpa [u, v, f, Pi.single_apply, eq_comm] using q.aux_sym_6188 m (g k)
  simpa [u, v, this, vecMul, dotProduct, Pi.single_apply] using q.aux_sym_6188 m e)
theorem aux_sym_5312 : ∃ V, aux_sym_9454 H H₀ Q V := by
  choose s f using q.σ.base.1
  choose t g using q.row
  exact ⟨_, q.aux_lem_28430 f fun k => g (s k)⟩
theorem aux_ne_zero_lem_383 (e : Q i j ≠ 0) (f : H₀.wt j ≠ 0) : H.wt i ≠ 0 := fun g => let ⟨_, w⟩ := q.aux_sym_5312; f (by rw [w i j e, g, zero_vecMul])
theorem aux_sym_139 (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : Q *ᵥ aux_sym_8738 j = Q i j • aux_sym_8738 i := funext fun a => by
  by_cases g : a = i
  · simp [g]
  · simpa [g] using not_not.1 fun u : Q a j ≠ 0 => g (H.one _ _ (q.aux_eq_lem_5298 e u rfl) f).symm
theorem aux_sym_2786 (e : Q i j ≠ 0) (f : H.wt i ≠ 0) (a : H.wt i + H.wt i' = 0) (b : H₀.wt j + H₀.wt j' = 0) : Q i' j' ≠ 0 := by
  obtain ⟨V, w⟩ := q.aux_sym_5312
  obtain ⟨c, u⟩ := q.row i'
  rwa [H₀.one j' c (by rw [w _ _ u, eq_neg_of_add_eq_zero_right a, eq_neg_of_add_eq_zero_right b, w _ _ e, neg_vecMul])
    (aux_sym_10.aux_ne_zero_lem_1050 b (q.aux_sym_4381 e f))]
theorem aux_sym_502 {Ψ g} (h : g ∈ U H₀ (⊤ : Subring ℂ) Ψ) : ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q := by
  refine aux_sym_10.aux_lem_13099 (P := fun g => ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q) ⟨1, one_mem _, by simp⟩ (fun j a _ c _ => ?_)
    (fun g g' ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨_, mul_mem b e, by rw [← Matrix.mul_assoc, c, Matrix.mul_assoc, f, Matrix.mul_assoc]⟩) h
  by_cases! e : ∀ i, Q i j = 0
  · have : Q * ad H₀.L ℂ (aux_sym_8738 j) = 0 := by rw [q.hm, show Q *ᵥ aux_sym_8738 j = 0 from funext fun i => by simp [e], aux_eq_zero_lem_1359, Matrix.zero_mul]
    exact ⟨1, one_mem _, by simp [aux_sym_5566.x, Matrix.mul_add, sq, ← Matrix.mul_assoc, this]⟩
  obtain ⟨i, e⟩ := e
  have := q.hm (aux_sym_8738 j)
  rw [q.aux_sym_139 e (q.aux_ne_zero_lem_383 e a), aux_sym_8511, Matrix.smul_mul] at this
  refine ⟨_, aux_mem_lem_2281 (q.aux_ne_zero_lem_383 e a) (AddSubgroup.mem_top _) (a := Q i j * c) (Subring.mem_top _), ?_⟩
  simp only [aux_sym_5566.x, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sq, ← Matrix.mul_assoc, this, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc _ Q, this, Matrix.mul_smul, ← Matrix.mul_assoc]
  module
theorem aux_decl_349 : ∃ S : Matrix (Fin n) (Fin N) ℂ, Q * S = 1 ∧ AuxStruct245 H₀.L (S * Q) := by
  obtain ⟨π, a, b, c, -⟩ := aux_sym_3763 (aux_sym_5284 q.σ₀) (W := LinearMap.ker Q.mulVecLin) fun x y m => show Q *ᵥ _ = 0 by
    rw [q.aux_sym_1028, show Q *ᵥ y = 0 from m, map_zero]
  obtain ⟨S, e⟩ := mulVec_surjective_iff_exists_right_inverse.1 q.aux_sym_625
  have z : Q * π = 0 := ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, zero_mulVec]; exact b x
  have z' : π * (1 - S * Q) = 1 - S * Q := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec]
    exact c _ (show Q *ᵥ _ = 0 by rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, e]; simp)
  refine ⟨(1 - π) * S, by rw [← Matrix.mul_assoc, Matrix.mul_sub, z, sub_zero, Matrix.mul_one, e], ?_⟩
  rw [show (1 - π) * S * Q = 1 - π by rw [Matrix.mul_assoc]; linear_combination (norm := noncomm_ring) z']
  exact fun y => (Commute.one_left _).sub_left (a y)
theorem lift (w : aux_sym_9454 H H₀ Q V) (ν) : ∃ h_step_20693, V *ᵥ h_step_20693 = ν ∧ (∀ j, Q *ᵥ aux_sym_8738 j = 0 → H₀.wt j ⬝ᵥ h_step_20693 = 0) ∧
    ∃ y, AuxNs165 H₀ h_step_20693 y ∧ ∀ z, Q *ᵥ z = 0 → B H₀.L y z = 0 := by
  obtain ⟨S, e, c⟩ := q.aux_decl_349
  obtain ⟨h, m, u⟩ := aux_exists_lem_4 q.σ ν
  obtain ⟨y, m', rfl⟩ := q.aux_eq_lem_6056 m
  have aux_sym_1112 : (S * Q) *ᵥ y ∈ aux_sym_8497 H₀ := aux_mem_lem_1709 q.σ₀ fun z a => by rw [← c.r, aux_eq_zero_lem_194 q.σ₀ a m', mulVec_zero]
  have z : ∀ z, Q *ᵥ z = 0 → B H₀.L ((S * Q) *ᵥ y) z = 0 := fun z a => by rw [← c.aux_sym_4565, c.r, ← mulVec_mulVec, a, mulVec_zero, map_zero]
  have aux_sym_7014 : ∀ j, Q *ᵥ aux_sym_8738 j = 0 → aux_decl_274 H₀ j ((S * Q) *ᵥ y) = 0 := fun j a =>
    (smul_eq_zero.1 ((aux_eq_lem_7534 aux_sym_1112 j).symm.trans (z _ a))).resolve_right aux_ne_zero_lem_291
  have aux_sym_619 : ∀ i j, Q i j ≠ 0 → aux_decl_274 H₀ j ((S * Q) *ᵥ y) = (H.wt i ⬝ᵥ ν : ℤ) := fun i j a => by
    rw [q.aux_sym_6188 aux_sym_1112 a, mulVec_mulVec, ← Matrix.mul_assoc, e, Matrix.one_mul, u]
  obtain ⟨h_step_20693, f⟩ := aux_sym_10270 q.σ₀ aux_sym_1112 fun j => (em (∃ i, Q i j ≠ 0)).elim (fun ⟨i, a⟩ => ⟨_, aux_sym_619 i j a⟩) fun a =>
    ⟨0, (aux_sym_7014 j (funext fun i => by simpa using not_exists.1 a i)).trans Int.cast_zero.symm⟩
  refine ⟨h_step_20693, aux_eq_lem_12124 q.σ fun i => ?_, fun j a => Int.cast_eq_zero.1 ((f j).symm.trans (aux_sym_7014 j a)), _, ⟨aux_sym_1112, f⟩, z⟩
  obtain ⟨j, a⟩ := q.row i
  exact (w.aux_decl_262 a _).symm.trans (Int.cast_injective ((f j).symm.trans (aux_sym_619 i j a)))
theorem aux_lem_361 (q' : AuxNs1334 H H₀ Q') {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1)
    (g : ∀ k, Q (s k) (t k) = 1) (g' : ∀ k, Q' (s k) (t k) = 1) : Q = Q' := by
  have w := q.aux_lem_28430 f fun k => g k ▸ one_ne_zero
  have w' := q'.aux_lem_28430 f fun k => g' k ▸ one_ne_zero
  have c : ∀ y ∈ aux_sym_8497 H₀, Q *ᵥ y = Q' *ᵥ y := fun y m => sub_eq_zero.1 (aux_eq_zero_lem_1426 q.σ (sub_mem (q.aux_sym_1814 y m) (q'.aux_sym_1814 y m)) fun i k a => by
    rw [H.one i (s k) (a.trans (f k).symm) (a ▸ fun z => by simpa using congrFun z k), map_sub, ← q.aux_sym_6188 m (g k ▸ one_ne_zero),
      ← q'.aux_sym_6188 m (g' k ▸ one_ne_zero), sub_self])
  choose r u using q.row
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 ∨ Q' i j ≠ 0 → r i = j := fun i j a b =>
    H₀.one _ _ ((w _ _ (u i)).trans (b.elim (w i j) (w' i j)).symm) (q.aux_sym_4381 (u i) a)
  have e : diagonal (fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) * Q = Q' := Matrix.ext fun i j => by
    rw [diagonal_mul]
    split_ifs with a
    · by_cases b : H₀.wt j = 0
      · simpa using congrFun (c _ (aux_mem_lem_393 (S := {0}) b)) i
      · rw [not_not.1 fun z => q.aux_ne_zero_lem_383 z b a, not_not.1 fun z => q'.aux_ne_zero_lem_383 z b a, mul_zero]
    · by_cases b : r i = j
      · rw [← b, div_mul_cancel₀ _ (u i)]
      · rw [not_not.1 fun z => b (k i j a (.inl z)), not_not.1 fun z => b (k i j a (.inr z)), mul_zero]
  obtain ⟨v, a⟩ := eq_of_complex_lem_402 q.σ (d := fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) (fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨x, rfl⟩ := q.aux_sym_625 x
    obtain ⟨y, rfl⟩ := q.aux_sym_625 y
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← complex_eq_lem_416, ← complex_eq_lem_416, ← q.aux_sym_1028, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, e, q'.aux_sym_1028]) fun i z => by
      obtain ⟨j, b⟩ := q'.row i
      exact b (by rw [← e, diagonal_mul, z, zero_mul])
  obtain rfl : v = 1 := funext fun k => Units.ext (by
    have := congrFun₂ e (s k) (t k)
    rwa [a, aux_sym_2003, diagonal_mul, g, g', mul_one, f, aux_sym_10.aux_eq_lem_6988] at this)
  rw [← e, a, aux_sym_10.aux_eq_lem_4341, Matrix.one_mul]
theorem mul {g : aux_sym_5046 N ℂ} (a : Lie.AuxNs120 H.L g) (b : g ∈ aux_sym_7328 H ℂ {0}) : AuxNs1334 H H₀ (g * Q) :=
  ⟨q.σ, q.σ₀, (aux_eq_lem_308 q.hm q.aux_sym_625 a).1, (aux_eq_lem_308 q.hm q.aux_sym_625 a).2, fun x m => mulVec_mulVec x g Q ▸ b _ (q.aux_sym_1814 x m)⟩
theorem aux_decl_387 {m m₀ ν h_step_20693 h h₀} (e : Q i j ≠ 0) (c : AuxNs1361 H i i' m ν) (c₀ : AuxNs1361 H₀ j j' m₀ h_step_20693) (a : AuxNs165 H ν h) (a₀ : AuxNs165 H₀ h_step_20693 h₀) :
    Q *ᵥ h₀ = h := by
  have k := q.aux_sym_1028 (aux_sym_8738 j) (aux_sym_8738 j')
  rw [q.aux_sym_139 e c.aux_sym_231, q.aux_sym_139 (q.aux_sym_2786 e c.aux_sym_231 c.aux_sym_2786 c₀.aux_sym_2786) c.aux_lem_193, complex_eq_lem_430 q.σ₀ c₀ a₀, map_smul, map_smul, LinearMap.smul_apply, complex_eq_lem_430 q.σ c a,
    mulVec_smul, smul_smul, smul_smul] at k
  have aux_sym_5555 := congrArg (aux_decl_274 H i) k
  rw [map_smul, map_smul, ← q.aux_sym_6188 a₀.1 e, a.2, a₀.2, c.two, c₀.two] at aux_sym_5555
  rw [← smul_left_injective ℂ (by norm_num) aux_sym_5555] at k
  exact smul_right_injective _ (div_ne_zero (Int.cast_ne_zero.2 c₀.ne) two_ne_zero) k
theorem aux_sym_5928 {m m₀ ν h_step_20693} (w : aux_sym_9454 H H₀ Q V) (e : Q i j ≠ 0) (c : AuxNs1361 H i i' m ν) (c₀ : AuxNs1361 H₀ j j' m₀ h_step_20693) : V *ᵥ h_step_20693 = ν :=
  aux_eq_lem_12124 q.σ fun a => Int.cast_injective (α := ℂ) (by
    obtain ⟨h, u⟩ := aux_exists_lem_4 q.σ ν
    obtain ⟨h₀, u₀⟩ := aux_exists_lem_4 q.σ₀ h_step_20693
    obtain ⟨b, f⟩ := q.row a
    rw [← w.aux_decl_262 f, ← u₀.2, q.aux_sym_6188 u₀.1 f, q.aux_decl_387 e c c₀ u u₀, u.2])
end AuxNs1334
theorem subring_complex_mem_of_matrix_lem (nil : subringISupDef) (σ : Std H) (σ₀ : Std H₀) (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q)
    (aux_sym_625 : Function.Surjective Q.mulVec) : ∃ k ∈ G H ⊤ (⊤ : Subring ℂ), AuxNs1334 H H₀ (k * Q) := by
  obtain ⟨y, m, u⟩ := aux_exists_lem_4 σ₀ 1
  obtain ⟨k, a, ν, e⟩ := (nil N l H σ).choose_spec.2 ⊤ ℂ (Q *ᵥ y) (eq_top_iff.2 fun v _ => by
    obtain ⟨w, rfl⟩ := aux_sym_625 v
    rw [pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem (H₀.wt j ⬝ᵥ 1) (Module.End.mem_eigenspace_iff.2 ?_)
    rw [toLin'_apply, mulVec_mulVec, ← hm, ← mulVec_mulVec, ← complex_eq_lem_416, map_smul, aux_eq_lem_7534 m, u, smul_comm, mulVec_smul])
  rw [aux_sym_8422 (aux_sym_5889 σ).1.two] at a
  obtain ⟨h1, h2⟩ := aux_eq_lem_308 hm aux_sym_625 ((aux_sym_5889 σ).1.aux_lem_22736 a)
  rw [mulVec_mulVec] at e
  refine ⟨k, a, σ, σ₀, h1, h2, fun x b => aux_mem_lem_1709 σ fun h c => ?_⟩
  obtain ⟨z, d, rfl⟩ := eq_of_matrix_complex_lem_289 h1 h2 m σ₀ (fun a f => u a ▸ Int.cast_ne_zero.2 (aux_sym_10.aux_sym_6287 (Λ := ⊤) σ₀ a f trivial)) e (fun i f => by simp [f]) c
  rw [complex_eq_lem_416, mulVec_mulVec x, ← h1, ← mulVec_mulVec, ← complex_eq_lem_416, aux_eq_zero_lem_194 σ₀ d b, mulVec_zero]

theorem eq_of_complex_lem_530 (i) (a : ℂ) (v) : aux_sym_5566.x H i a *ᵥ v = v + a • B H.L (aux_sym_8738 i) v + (a ^ 2 / 2) • B H.L (aux_sym_8738 i) (B H.L (aux_sym_8738 i) v) := by
  simp [aux_sym_5566.x, add_mulVec, smul_mulVec, complex_eq_lem_416, sq, div_eq_inv_mul]
variable (H) in
structure AuxNs6463 (s : Finset (Fin N)) (op : Fin N → Fin N) (m : Fin N → ℤ) (ν : Fin N → Fin l → ℤ) (h : Fin N → aux_sym_3583 N ℂ) : Prop where
  σ : Std H
  aux_sym_3150 : ∀ o, H.wt o ≠ 0 → AuxNs1361 H o (op o) (m o) (ν o)
  co : ∀ o, AuxNs165 H (ν o) (h o)
  aux_sym_638 : ∀ o ∈ s, H.wt o ≠ 0
  aux_sym_4253 : ∀ o ∈ s, ∀ o' ∈ s, o ≠ o' → ∀ a b v, a = o ∨ a = op o → b = o' ∨ b = op o' → B H.L (aux_sym_8738 a) (B H.L (aux_sym_8738 b) v) = 0
namespace AuxNs6463
variable {s op m ν h o o' a} (r : AuxNs6463 H s op m ν h) (u : o ∈ s) (u' : o' ∈ s) (d : o ≠ o')
include r u
theorem aux_lem_419 : (m o : ℂ) / 2 ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (r.aux_sym_3150 o (r.aux_sym_638 o u)).ne) two_ne_zero
theorem aux_sym_2110 : B H.L (aux_sym_8738 o) (aux_sym_8738 (op o)) = ((m o : ℂ) / 2) • h o := complex_eq_lem_430 r.σ (r.aux_sym_3150 o (r.aux_sym_638 o u)) (r.co o)
theorem aux_sym_8600 : B H.L (aux_sym_8738 o) (h o) = -(2 : ℂ) • aux_sym_8738 o := by rw [aux_sym_144, aux_eq_lem_7534 (r.co o).1, (r.co o).2, (r.aux_sym_3150 o (r.aux_sym_638 o u)).two]; simp
theorem aux_sym_10434 : B H.L (aux_sym_8738 (op o)) (h o) = (2 : ℂ) • aux_sym_8738 (op o) := by rw [aux_sym_144, aux_eq_lem_7534 (r.co o).1, (r.co o).2, (r.aux_sym_3150 o (r.aux_sym_638 o u)).aux_sym_4350]; simp
include u' d
theorem aux_sym_3657 (e : a = o ∨ a = op o) : B H.L (aux_sym_8738 a) (h o') = 0 ∧ B H.L (aux_sym_8738 a) (aux_sym_8738 o') = 0 ∧ B H.L (aux_sym_8738 a) (aux_sym_8738 (op o')) = 0 := by
  have h1 := r.aux_sym_4253 o u o' u' d a _ (aux_sym_8738 (op o')) e (.inl rfl)
  have h2 := r.aux_sym_4253 o u o' u' d a _ (h o') e (.inl rfl)
  have h3 := r.aux_sym_4253 o u o' u' d a _ (h o') e (.inr rfl)
  rw [r.aux_sym_2110 u', map_smul] at h1
  rw [r.aux_sym_8600 u', map_smul] at h2
  rw [r.aux_sym_10434 u', map_smul] at h3
  exact ⟨(smul_eq_zero.1 h1).resolve_left (r.aux_lem_419 u'), (smul_eq_zero.1 h2).resolve_left (by norm_num), (smul_eq_zero.1 h3).resolve_left two_ne_zero⟩
theorem aux_decl_262 : H.wt o ⬝ᵥ ν o' = 0 := by
  have := (r.aux_sym_3657 u u' d (.inl rfl)).1
  rw [aux_sym_144, aux_eq_lem_7534 (r.co _).1, (r.co _).2, neg_eq_zero] at this
  exact Int.cast_eq_zero.1 ((smul_eq_zero.1 this).resolve_right aux_ne_zero_lem_291)
theorem aux_sym_62 (b) : H.wt b ⬝ᵥ ν o = 0 ∨ H.wt b ⬝ᵥ ν o' = 0 := by
  have k : ∀ a, a = o ∨ a = op o → B H.L (aux_sym_8738 a) (B H.L (B H.L (aux_sym_8738 o') (aux_sym_8738 (op o'))) (aux_sym_8738 b)) = 0 := fun a e => by
    rw [← sub_eq_iff_eq_add.2 (aux_sym_7980 _ _ _), map_sub, r.aux_sym_4253 o u o' u' d a _ _ e (.inl rfl), r.aux_sym_4253 o u o' u' d a _ _ e (.inr rfl), sub_self]
  have := aux_sym_7980 (L := H.L) (aux_sym_8738 o) (aux_sym_8738 (op o)) (B H.L (B H.L (aux_sym_8738 o') (aux_sym_8738 (op o'))) (aux_sym_8738 b))
  rw [k _ (.inl rfl), k _ (.inr rfl), r.aux_sym_2110 u, r.aux_sym_2110 u'] at this
  simpa [aux_eq_lem_7534 (r.co _).1, (r.co _).2, (r.aux_sym_3150 o (r.aux_sym_638 o u)).ne, (r.aux_sym_3150 o' (r.aux_sym_638 o' u')).ne, or_comm] using this.symm
omit u u' d in
theorem aux_sym_7321 {A : Subring ℂ} {Ψ} (x y z : Fin N → ℂ) (p : ∀ o ∈ s, H.wt o ∈ Ψ ∧ H.wt (op o) ∈ Ψ ∧ z o ≠ 0 ∧ z o + x o ≠ 0 ∧
    z o ^ 2 = x o ^ 2 + m o / 2 * y o * y (op o) ∧ -y o / (2 * z o) ∈ A ∧ y (op o) / (z o + x o) ∈ A) : ∃ g ∈ U H A Ψ, ∀ v ∈ aux_sym_8497 H,
      g *ᵥ v = v + ∑ o ∈ s, (aux_decl_274 H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • aux_sym_8738 o + y (op o) • aux_sym_8738 (op o)) - h o) := by
  suffices ∀ t ⊆ s, ∃ g ∈ U H A Ψ, ∀ v ∈ aux_sym_8497 H,
      g *ᵥ v = v + ∑ o ∈ t, (aux_decl_274 H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • aux_sym_8738 o + y (op o) • aux_sym_8738 (op o)) - h o) from this s le_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨1, one_mem _, by simp⟩
  | insert o t b ih =>
    intro le
    obtain ⟨u, le⟩ := Finset.insert_subset_iff.1 le
    obtain ⟨g, g1, g2⟩ := ih le
    obtain ⟨p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726, aux_sym_8279, aux_sym_9678⟩ := p o u
    have c := r.aux_sym_3150 o (r.aux_sym_638 o u)
    have f : ∀ v, B H.L (aux_sym_8738 o) v = 0 → B H.L (aux_sym_8738 (op o)) v = 0 →
        aux_sym_5566.x H (op o) (y (op o) / (z o + x o)) *ᵥ aux_sym_5566.x H o (-y o / (2 * z o)) *ᵥ v = v := fun v a b => by simp [eq_of_complex_lem_530, a, b]
    refine ⟨_, mul_mem (aux_mem_lem_1901 c.aux_lem_193 p2 aux_sym_9678) (mul_mem (aux_mem_lem_1901 c.aux_sym_231 p1 aux_sym_8279) g1), fun v w => ?_⟩
    have f1 := f (v - (aux_decl_274 H o v / 2) • h o) (by rw [map_sub, map_smul, r.aux_sym_8600 u, aux_sym_144, aux_eq_lem_7534 w]; module)
      (by rw [map_sub, map_smul, r.aux_sym_10434 u, aux_sym_144, aux_eq_lem_7534 w, aux_lem_24452 r.σ w c.aux_sym_2786]; module)
    have k : ∀ a, a = o ∨ a = op o → B H.L (aux_sym_8738 a) (∑ o ∈ t, (aux_decl_274 H o v / 2) •
        ((z o)⁻¹ • (x o • h o + y o • aux_sym_8738 o + y (op o) • aux_sym_8738 (op o)) - h o)) = 0 := fun a e => by
      rw [map_sum]
      exact Finset.sum_eq_zero fun o' w => by
        obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := r.aux_sym_3657 u (le w) (fun q => b (q ▸ w)) e
        simp [aux_sym_5336, aux_sym_5555, aux_sym_3657]
    have aux_sym_2616 : aux_sym_5566.x H (op o) (y (op o) / (z o + x o)) *ᵥ aux_sym_5566.x H o (-y o / (2 * z o)) *ᵥ h o =
        (z o)⁻¹ • (x o • h o + y o • aux_sym_8738 o + y (op o) • aux_sym_8738 (op o)) := by
      simp only [eq_of_complex_lem_530, r.aux_sym_8600 u, r.aux_sym_10434 u, aux_sym_144 (aux_sym_8738 (op o)) (aux_sym_8738 o), r.aux_sym_2110 u, map_add, map_smul, map_neg, aux_lem_12035, smul_zero, add_zero]
      match_scalars
      · field_simp; linear_combination 2 * aux_sym_7726
      · field_simp
      · field_simp; linear_combination 2 * y (op o) * aux_sym_7726
    rw [← mulVec_mulVec, ← mulVec_mulVec, g2 v w, mulVec_add, mulVec_add, f _ (k _ (.inl rfl)) (k _ (.inr rfl)), Finset.sum_insert b, ← aux_sym_2616]
    rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul] at f1
    linear_combination (norm := module) f1
end AuxNs6463

end aux_sym_6671.aux_sym_6390.aux_sym_8820
