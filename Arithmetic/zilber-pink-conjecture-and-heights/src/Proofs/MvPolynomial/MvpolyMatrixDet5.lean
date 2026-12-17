import Proofs.Convex.ConvexMvpolyMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620
open aux_sym_9078 Matrix Complex
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
variable {g : ℕ}

namespace aux_sym_360
variable {ν : Type} {φ : ν → complexDef_360 g → ℂ} {b b' : ℕ} {f f' : complexDef_360 g → ℂ}
theorem const (z : ℂ) : aux_sym_360 φ b fun _ => z := ⟨.C z, by simp, fun _ _ => by simp⟩
theorem aux_sym_353 (a : ν) : aux_sym_360 φ 1 (φ a) := ⟨.X a, by simp, fun _ _ => by simp⟩
theorem mono (h : aux_sym_360 φ b f) (hb : b ≤ b' := by norm_num) : aux_sym_360 φ b' f := let ⟨P, h1, h2⟩ := h; ⟨P, h1.trans hb, h2⟩
theorem congr (h : aux_sym_360 φ b f) (e : ∀ v ∈ aux_sym_6687 g, f' v = f v) : aux_sym_360 φ b f' :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, fun v aux_sym_6589 => (e v aux_sym_6589).trans (h2 v aux_sym_6589)⟩
theorem add (h : aux_sym_360 φ b f) (h' : aux_sym_360 φ b f') : aux_sym_360 φ b fun v => f v + f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h3), fun v aux_sym_6589 => by rw [map_add, ← h2 v aux_sym_6589, ← h4 v aux_sym_6589]⟩
theorem mul (h : aux_sym_360 φ b f) (h' : aux_sym_360 φ b' f') : aux_sym_360 φ (b + b') fun v => f v * f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h3), fun v aux_sym_6589 => by rw [map_mul, ← h2 v aux_sym_6589, ← h4 v aux_sym_6589]⟩
theorem aux_sym_828 (z : ℂ) (h : aux_sym_360 φ b f) : aux_sym_360 φ b fun v => z * f v := ((const z : aux_sym_360 φ 0 _).mul h).mono (by omega)
theorem aux_sym_191 (h : aux_sym_360 φ b f) : aux_sym_360 φ b fun v => -f v := (h.aux_sym_828 (-1)).congr fun _ _ => by ring
theorem aux_sym_60 (h : aux_sym_360 φ b f) (h' : aux_sym_360 φ b f') : aux_sym_360 φ b fun v => f v - f' v := (h.add h'.aux_sym_191).congr fun _ _ => by ring
theorem aux_sym_39 {ι : Type} (s : Finset ι) {F : ι → complexDef_360 g → ℂ} (h : ∀ i, aux_sym_360 φ b (F i)) : aux_sym_360 φ b fun v => ∑ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).congr fun _ _ => by simp
  | insert a s ha ih => exact ((h a).add ih).congr fun _ _ => Finset.sum_insert ha
theorem aux_decl_100 {ι : Type} (s : Finset ι) {F : ι → complexDef_360 g → ℂ} (h : ∀ i, aux_sym_360 φ b (F i)) :
    aux_sym_360 φ (s.card * b) fun v => ∏ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).congr fun _ _ => by simp
  | insert a s ha ih =>
    exact (((h a).mul ih).mono (by rw [Finset.card_insert_of_notMem ha]; nlinarith)).congr fun _ _ => Finset.prod_insert ha
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : complexDef_360 g → Matrix n n ℂ} (h : ∀ i j, aux_sym_360 φ b fun v => A v i j) :
    aux_sym_360 φ (Fintype.card n * b) fun v => (A v).det :=
  (aux_sym_39 Finset.univ fun σ : Equiv.Perm n => (aux_decl_100 Finset.univ fun i => h (σ i) i).aux_sym_828 ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr
    fun _ _ => Matrix.det_apply' _
theorem rename {ν' : Type} {φ' : ν' → complexDef_360 g → ℂ} (e : ν → ν') (he : ∀ a, φ' (e a) = φ a) (h : aux_sym_360 φ b f) : aux_sym_360 φ' b f :=
  let ⟨P, h1, h2⟩ := h
  ⟨MvPolynomial.rename e P, (MvPolynomial.totalDegree_rename_le _ _).trans h1, fun v aux_sym_6589 => by
    rw [h2 v aux_sym_6589, MvPolynomial.eval_rename]; congr 2; funext a; simp [he]⟩
end aux_sym_360

namespace P
def aux_sym_9778 (aux_sym_7527 : convexComplexExpDef) (g : ℕ) : Subalgebra ℂ (aux_sym_2711 g → ℂ) where
  carrier := {F | AuxNs790 F}
  mul_mem' a b := ((aux_sym_7527 g).2.2.1 _ _ a b).2
  add_mem' a b := ((aux_sym_7527 g).2.2.1 _ _ a b).1
  algebraMap_mem' z := (aux_sym_7527 g).1 z
section
variable (aux_sym_7527 : convexComplexExpDef)
include aux_sym_7527
theorem of_complex_lem_737 (z : ℂ) : AuxNs790 fun _ : aux_sym_2711 g => z := (aux_sym_7527 g).1 z
theorem complex_lem_246 : AuxNs790 (1 : aux_sym_2711 g → ℂ) := (aux_sym_7527 g).1 1
theorem aux_lem_6956 (w : aux_sym_2711 g) : AuxNs790 fun u => u ⬝ᵥ w := ((aux_sym_7527 g).2.1 w).1
theorem aux_lem_20040 (w : aux_sym_2711 g) : AuxNs790 (aux_sym_3994 w) := ((aux_sym_7527 g).2.1 w).2
theorem aux_lem_2488 (i : Fin g) : AuxNs790 fun u : aux_sym_2711 g => u i := by simpa using aux_lem_6956 aux_sym_7527 (Pi.single i 1)
theorem aux_lem_23421 {F F' : aux_sym_2711 g → ℂ} (h : AuxNs790 F) (h' : AuxNs790 F') : AuxNs790 fun u => F u * F' u := (aux_sym_9778 aux_sym_7527 g).mul_mem h h'
theorem aux_sym_5575 {F F' : aux_sym_2711 g → ℂ} (h : AuxNs790 F) (h' : AuxNs790 F') : AuxNs790 fun u => F u + F' u := (aux_sym_9778 aux_sym_7527 g).add_mem h h'
theorem of_complex_lem_841 {F F' : aux_sym_2711 g → ℂ} (h : AuxNs790 F) (h' : AuxNs790 F') : AuxNs790 fun u => F u - F' u := (aux_sym_9778 aux_sym_7527 g).sub_mem h h'
theorem of_complex_lem_53 {F : aux_sym_2711 g → ℂ} (h : AuxNs790 F) (k : ℕ) : AuxNs790 fun u => F u ^ k := (aux_sym_9778 aux_sym_7527 g).pow_mem h k
theorem sum_mem_of_complex_finset_lem_16 {ι : Type} (s : Finset ι) {F : ι → aux_sym_2711 g → ℂ} (h : ∀ i, AuxNs790 (F i)) : AuxNs790 fun u => ∑ i ∈ s, F i u := by
  have : AuxNs790 (∑ i ∈ s, F i) := (aux_sym_9778 aux_sym_7527 g).sum_mem fun i _ => h i
  convert this using 2; simp
theorem aux_lem_2794 (M : ℕ) (v : complexDef_360 g) (i : Fin g) : AuxNs790 (aux_sym_10534 M v i) := aux_lem_6956 aux_sym_7527 fun j => (aux_sym_5487 M v)⁻¹ j i
theorem aux_mem_lem_1557 {v : complexDef_360 g} (h : v ∈ aux_sym_6687 g) : v ∈ aux_sym_7103 g := (aux_sym_7527 g).2.2.2.1 h
theorem aux_lem_10128 (M : ℕ) (c : aux_sym_6119 g M) : AuxNs1027 (aux_sym_3296 M c) := ((aux_sym_7527 g).2.2.2.2.2.2.2 M c 0).1
theorem aux_lem_19156 {M : ℕ} (hM : aux_sym_5128 g M) (k : Fin g → ℤ) (c : aux_sym_6975 g → ℕ) : AuxNs1027 (aux_sym_4578 M k c) :=
  (aux_sym_7527 g).2.2.2.2.2.2.1 _ _ _ (by
    have : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) hM.1
    have := Nat.le_of_dvd this hM.2
    omega)
variable {μ : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ} (hμ : AuxNs1027 μ) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g)
include hμ
omit aux_sym_7527 in
theorem AuxNs1027.aux_sym_828 (z : ℂ) (F : aux_sym_2711 g → ℂ) : μ (fun u => z * F u) v = z * μ F v := hμ.smul z F v
include aux_sym_6589
omit aux_sym_7527 in
theorem AuxNs1027.add' {F F' : aux_sym_2711 g → ℂ} (h : AuxNs790 F) (h' : AuxNs790 F') : μ (fun u => F u + F' u) v = μ F v + μ F' v :=
  hμ.add F F' h h' v aux_sym_6589
theorem AuxNs1027.sub' {F F' : aux_sym_2711 g → ℂ} (h : AuxNs790 F) (h' : AuxNs790 F') : μ (fun u => F u - F' u) v = μ F v - μ F' v := by
  have := hμ.add' aux_sym_6589 (of_complex_lem_841 aux_sym_7527 h h') h'
  simp only [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm
theorem AuxNs1027.aux_sym_39 {ι : Type} (s : Finset ι) (z : ι → ℂ) {F : ι → aux_sym_2711 g → ℂ} (h : ∀ i, AuxNs790 (F i)) :
    μ (fun u => ∑ i ∈ s, z i * F i u) v = ∑ i ∈ s, z i * μ (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hμ.aux_sym_828 (v := v) 0 fun _ => 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hμ.add' aux_sym_6589 (aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 _) (h a)) (sum_mem_of_complex_finset_lem_16 aux_sym_7527 s fun i => aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 _) (h i)), ih, hμ.aux_sym_828]
end

theorem aux_eq_lem_11870 (M : ℕ) (v : complexDef_360 g) (i j : Fin g) : aux_sym_260 M v j i = aux_sym_260 M v i j := by
  have h : (aux_decl_370 M v)ᵀ = aux_decl_370 M v := by ext i j; simp [aux_decl_370, mul_comm]
  have : (aux_sym_260 M v)ᵀ = aux_sym_260 M v := by simp [aux_sym_260, transpose_mul, h, Matrix.mul_assoc]
  exact congrFun (congrFun this i) j

def AuxStruct76 (F : ℕ → ℂ → ℂ) (n : ℕ) : Prop := ∀ k < n, ∀ x, HasDerivAt (F k) (F (k + 1) x) x

theorem aux_decl_168 {G G' : ℕ → ℂ → ℂ} (h : AuxStruct76 G 3) (h' : AuxStruct76 G' 3) (i j : ℕ) (s ε t : ℂ) (hi : i < 3 := by norm_num)
    (hj : j < 3 := by norm_num) : HasDerivAt (fun t => G i ((s + t) / 2) * G' j ((s + ε * t) / 2))
      ((G (i + 1) ((s + t) / 2) * G' j ((s + ε * t) / 2) + ε * (G i ((s + t) / 2) * G' (j + 1) ((s + ε * t) / 2))) / 2) t := by
  have a := (h i hi ((s + t) / 2)).comp t (((hasDerivAt_id t).const_add s).div_const 2)
  have b := (h' j hj ((s + ε * t) / 2)).comp t ((((hasDerivAt_id t).const_mul ε).const_add s).div_const 2)
  refine HasDerivAt.congr_deriv (a.mul b) ?_
  simp only [Function.comp, id]; ring

theorem aux_sym_3244 {D : Type} [Fintype D] {z : D → ℂ} {F F' : ℂ → ℂ} {P P' : D → ℂ → ℂ} (e : ∀ x, F x = ∑ d, z d * P d x)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hP : ∀ d x, HasDerivAt (P d) (P' d x) x) (x : ℂ) : F' x = ∑ d, z d * P' d x :=
  (hF x).unique (by rw [funext e]; exact HasDerivAt.fun_sum fun d _ => (hP d x).const_mul (z d))

theorem aux_sym_110 {D : Type} [Fintype D] (z : D → ℂ) {a b : ℕ → ℂ → ℂ} {G G' : D → ℕ → ℂ → ℂ} (K : ℂ) (ha : AuxStruct76 a 4)
    (hb : AuxStruct76 b 4) (hG : ∀ d, AuxStruct76 (G d) 3) (hG' : ∀ d, AuxStruct76 (G' d) 3) (aux_sym_3389 : b 0 0 = 1) (aux_sym_6691 : b 2 0 = 0)
    (e : ∀ s t, a 0 s * b 0 t * K = ∑ d, z d * (G d 0 ((s + t) / 2) * G' d 0 ((s + -1 * t) / 2))) :
    a 2 0 * K = ∑ d, z d * (G d 1 0 * G' d 1 0) ∧ a 3 0 * K = ∑ d, z d * ((G d 2 0 * G' d 1 0 + G d 1 0 * G' d 2 0) / 2) ∧
      a 4 0 * K = ∑ d, z d * ((G d 3 0 * G' d 1 0 + 2 * (G d 2 0 * G' d 2 0) + G d 1 0 * G' d 3 0) / 4) := by
  have aux_sym_10340 := fun s => aux_sym_3244 (aux_sym_3244 (e s) (fun t => ((hb 0 (by norm_num) t).const_mul _).mul_const K)
    fun d t => aux_decl_168 (hG d) (hG' d) 0 0 s (-1) t) (fun t => ((hb 1 (by norm_num) t).const_mul _).mul_const K)
    (fun d t => ((aux_decl_168 (hG d) (hG' d) 1 0 s (-1) t).fun_add ((aux_decl_168 (hG d) (hG' d) 0 1 s (-1) t).const_mul _)).div_const 2) 0
  have aux_sym_9461 : ∀ s, a 0 s * K = ∑ d, z d * (G d 0 ((0 + s) / 2) * G' d 0 ((0 + 1 * s) / 2)) := fun s => by
    simpa [aux_sym_3389] using e s 0
  have A := fun k hk s => (ha k hk s).mul_const K
  have aux_sym_2033 := aux_sym_3244 (aux_sym_3244 aux_sym_9461 (A 0 (by norm_num)) fun d t => aux_decl_168 (hG d) (hG' d) 0 0 0 1 t) (A 1 (by norm_num))
    fun d t => ((aux_decl_168 (hG d) (hG' d) 1 0 0 1 t).fun_add ((aux_decl_168 (hG d) (hG' d) 0 1 0 1 t).const_mul _)).div_const 2
  have O : ∀ s, a 2 s * K = ∑ d, z d * (G d 1 ((0 + s) / 2) * G' d 1 ((0 + 1 * s) / 2)) := fun s => by
    have h1 := aux_sym_10340 s
    have h2 := aux_sym_2033 s
    simp only [zero_add, one_add_one_eq_two, aux_sym_6691, mul_zero, zero_mul, add_zero, one_mul] at h1 h2 ⊢
    rw [h2, ← sub_zero (∑ d, _), h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have aux_sym_3143 := aux_sym_3244 O (A 2 (by norm_num)) fun d t => aux_decl_168 (hG d) (hG' d) 1 1 0 1 t
  have aux_sym_1772 := aux_sym_3244 aux_sym_3143 (A 3 (by norm_num))
    (fun d t => ((aux_decl_168 (hG d) (hG' d) 2 1 0 1 t).fun_add ((aux_decl_168 (hG d) (hG' d) 1 2 0 1 t).const_mul _)).div_const 2) 0
  refine ⟨by simpa using O 0, by simpa using aux_sym_3143 0, aux_sym_1772.trans (Finset.sum_congr rfl fun d _ => ?_)⟩
  simp only [zero_add, mul_zero, zero_div, one_mul]; ring

def aux_sym_297 (a b : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => a 0 x * b 0 x
  | 1, x => a 1 x * b 0 x + a 0 x * b 1 x
  | 2, x => a 2 x * b 0 x + 2 * (a 1 x * b 1 x) + a 0 x * b 2 x
  | _ + 3, x => a 3 x * b 0 x + 3 * (a 2 x * b 1 x) + 3 * (a 1 x * b 2 x) + a 0 x * b 3 x
theorem AuxStruct76.aux_sym_297 {a b : ℕ → ℂ → ℂ} (ha : AuxStruct76 a 4) (hb : AuxStruct76 b 4) : AuxStruct76 (aux_sym_297 a b) 3 := by
  intro k hk x
  have m := fun i j (hi : i < 4) (hj : j < 4) => (ha i hi x).fun_mul (hb j hj x)
  interval_cases k
  · exact m 0 0 (by norm_num) (by norm_num)
  · refine HasDerivAt.congr_deriv ((m 1 0 (by norm_num) (by norm_num)).fun_add (m 0 1 (by norm_num) (by norm_num))) ?_
    simp only [P.aux_sym_297]; ring
  · refine HasDerivAt.congr_deriv (((m 2 0 (by norm_num) (by norm_num)).fun_add ((m 1 1 (by norm_num) (by norm_num)).const_mul 2)).fun_add
      (m 0 2 (by norm_num) (by norm_num))) ?_
    simp only [P.aux_sym_297]; ring

def aux_decl_181 (h T : ℂ) (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => exp (-h * x ^ 2 / 2) * f 0 x / T
  | 1, x => exp (-h * x ^ 2 / 2) * (f 1 x - h * x * f 0 x) / T
  | 2, x => exp (-h * x ^ 2 / 2) * (f 2 x - 2 * h * x * f 1 x + (h ^ 2 * x ^ 2 - h) * f 0 x) / T
  | 3, x => exp (-h * x ^ 2 / 2) * (f 3 x - 3 * h * x * f 2 x + 3 * (h ^ 2 * x ^ 2 - h) * f 1 x +
      (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 0 x) / T
  | _ + 4, x => exp (-h * x ^ 2 / 2) * (f 4 x - 4 * h * x * f 3 x + 6 * (h ^ 2 * x ^ 2 - h) * f 2 x +
      4 * (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 1 x + (h ^ 4 * x ^ 4 - 6 * h ^ 3 * x ^ 2 + 3 * h ^ 2) * f 0 x) / T
theorem AuxStruct76.aux_decl_181 (h T : ℂ) {f : ℕ → ℂ → ℂ} (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x) : AuxStruct76 (aux_decl_181 h T f) 4 := by
  intro k hk x
  have e := (((hasDerivAt_pow 2 x).const_mul (-h)).div_const 2).cexp
  have x1 := fun c : ℂ => (hasDerivAt_id' x).const_mul c
  have aux_sym_9368 := ((hasDerivAt_pow 2 x).const_mul (h ^ 2)).sub_const h
  have aux_sym_9616 := (x1 (3 * h ^ 2)).fun_sub ((hasDerivAt_pow 3 x).const_mul (h ^ 3))
  interval_cases k
  · refine HasDerivAt.congr_deriv ((e.fun_mul (hf 0 x)).div_const T) ?_
    simp only [P.aux_decl_181]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((hf 1 x).fun_sub ((x1 h).fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.aux_decl_181]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul (((hf 2 x).fun_sub ((x1 (2 * h)).fun_mul (hf 1 x))).fun_add (aux_sym_9368.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.aux_decl_181]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((((hf 3 x).fun_sub ((x1 (3 * h)).fun_mul (hf 2 x))).fun_add
      ((aux_sym_9368.const_mul 3).fun_mul (hf 1 x))).fun_add (aux_sym_9616.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.aux_decl_181]; push_cast; ring

end P
end aux_sym_3620
