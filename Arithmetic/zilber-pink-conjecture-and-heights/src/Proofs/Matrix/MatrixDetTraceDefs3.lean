import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet202
import Proofs.Matrix.MatrixLinearMapFinset3
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_5566.MatrixDetNs54
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R] {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : aux_sym_5046 n R}

variable (H R) in
structure AuxNs1249 : Prop extends AuxStruct77 H R where
  aux_sym_8325 : Std H
  aux_sym_3150 : ∀ i j, H.wt i ≠ 0 → H.wt i + H.wt j = 0 → ∃ m ν, AuxNs1361 H i j m ν ∧ IsUnit (m : R)
  sep : ∀ a b k, H.wt a k - H.wt b k ≠ 0 → IsUnit ((H.wt a k - H.wt b k : ℤ) : R)
  str : ∀ i a b, H.L.c i a b ≠ 0 → IsUnit ((H.L.c i a b : ℤ) : R)
theorem aux_lem_11270 (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → AuxNs1249 H R := by
  choose m ν hc using fun p : {p : Fin n × Fin n // H.wt p.1 ≠ 0 ∧ H.wt p.1 + H.wt p.2 = 0} => σ.aux_sym_3150 p.2.1 p.2.2
  obtain ⟨c1, h1⟩ := Finite.exists_le fun p => (m p).natAbs
  obtain ⟨c2, h2⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin l => (H.wt p.1 p.2.2 - H.wt p.2.1 p.2.2).natAbs
  obtain ⟨aux_sym_10146, h3⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin n => (H.L.c p.1 p.2.1 p.2.2).natAbs
  exact ⟨(aux_sym_6671.aux_sym_9261 H.L ℤ).det.natAbs + 3 + c1 + c2 + aux_sym_10146, fun c hk R _ h => ⟨σ.aux_sym_1573 (by omega) h, σ,
    fun i j a b => ⟨_, _, hc ⟨(i, j), a, b⟩, aux_sym_9398 h (hc _).ne ((h1 _).trans (by omega))⟩,
    fun a b k e => aux_sym_9398 h e ((h2 (a, b, k)).trans (by omega)), fun i a b e => aux_sym_9398 h e ((h3 (i, a, b)).trans (by omega))⟩⟩
theorem AuxNs1249.map (γ : AuxNs1249 H R) {R' : Type} [CommRing R'] (φ : R →+* R') : AuxNs1249 H R' := by
  have k : ∀ {z : ℤ}, IsUnit (z : R) → IsUnit (z : R') := fun h => by simpa using h.map φ
  refine ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, ?_, fun i hi => ?_⟩, γ.aux_sym_8325,
    fun i j a b => let ⟨m, ν, c, d⟩ := γ.aux_sym_3150 i j a b; ⟨m, ν, c, k d⟩, fun a b s e => k (γ.sep a b s e), fun a b s e => k (γ.str a b s e)⟩
  · rw [det_eq_lem_81]; exact k (det_eq_lem_81 (H := H) (R := R) ▸ γ.aux_sym_9261)
  · have := congrArg (Int.castRingHom R').mapMatrix (γ.aux_sym_8325.aux_sym_8728 i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from aux_sym_7816 i] at this
    rw [aux_sym_7816]; exact this
theorem aux_sym_2786 (σ : Std H) (i) : ∃ j, H.wt i + H.wt j = 0 := (σ.aux_sym_2786 i).imp fun _ h => h.1
theorem aux_eq_lem_16109 (e : H.wt i + H.wt j = 0) (ν) : H.wt j ⬝ᵥ ν = -(H.wt i ⬝ᵥ ν) := by rw [eq_neg_of_add_eq_zero_right e, neg_dotProduct]
theorem aux_mem_lem_1490 (e : H.wt i + H.wt j = 0) (h : H.wt i ∈ Λ) : H.wt j ∈ Λ := by rw [eq_neg_of_add_eq_zero_right e]; exact neg_mem h
theorem aux_ne_zero_lem_1050 (e : H.wt i + H.wt j = 0) (h : H.wt i ≠ 0) : H.wt j ≠ 0 := fun a => h (by simpa [a] using e)
theorem aux_sym_3209 (h : H.wt i ⬝ᵥ ν ≠ 0) : H.wt i ≠ 0 := fun a => h (by rw [a, zero_dotProduct])
theorem aux_decl_44 (c : AuxNs1361 H i j m ν) {a} (h : 0 < H.wt a ⬝ᵥ ν) : ∃ b, H.L.c i a b ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.aux_sym_1028 a) a
  have z : ∀ b, H.L.c i b a = 0 := fun b => by_contra fun f => by
    have := (c.aux_sym_2926 b).2; rw [H.aux_sym_8744 _ _ _ f, add_dotProduct, c.two] at this; omega
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply_eq] at this
  simp [e, z, c.ne, h.ne'] at this
theorem mid (c : AuxNs1361 H i j m ν) : ∃ a, H.L.c i a j ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.aux_sym_1028 i) i
  rw [H.L.jac, Finset.sum_eq_zero fun k _ => by rw [e, zero_smul], Matrix.smul_apply, Matrix.smul_apply, diagonal_apply_eq,
    c.two] at this
  simp [c.ne] at this
theorem aux_ne_zero_lem_1029 (hi : H.wt i = 0) {a b} (h : H.L.c i a b ≠ 0) : a = b ∧ H.wt a ≠ 0 := by
  have k : ∀ {i a b}, H.wt i = 0 → H.L.c i a b ≠ 0 → a = b := fun {i a b} hi h => by_contra fun e => h (by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (H.aux_sym_5874 i b hi)
    simpa [aux_sym_7816, e, eq_comm] using congrFun ht a)
  obtain rfl := k hi h
  refine ⟨rfl, fun e => ?_⟩
  obtain rfl := k e (a := a) (b := i) fun f => h (by rw [H.L.alt, f, neg_zero])
  have := H.L.alt a a a
  omega
theorem aux_eq_zero_lem_84 (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [aux_sym_7816, show H.L.c i a i = 0 by omega]
theorem aux_sym_139 (h : ∀ a, a ≠ i → g a j = 0) : g *ᵥ Pi.single j 1 = g i j • (Pi.single i 1 : aux_sym_3583 n R) := funext fun a => by
  by_cases e : a = i
  · simp [e]
  · simp [e, h a e]
theorem aux_eq_lem_11262 (d : Fin n → R) (i) : diagonal d *ᵥ Pi.single i 1 = d i • (Pi.single i 1 : aux_sym_3583 n R) := by
  rw [aux_sym_139 (g := diagonal d) (i := i) fun a h => diagonal_apply_ne _ h, diagonal_apply_eq]

def aux_sym_78 (u : Fin l → Rˣ) (v : Fin l → ℤ) : Rˣ := ∏ k, u k ^ v k
variable {u : Fin l → Rˣ}
theorem aux_eq_lem_11489 (u : Fin l → Rˣ) (v w) : aux_sym_78 u (v + w) = aux_sym_78 u v * aux_sym_78 u w := by simp [aux_sym_78, _root_.zpow_add, Finset.prod_mul_distrib]
theorem aux_eq_lem_6508 (u : Fin l → Rˣ) : aux_sym_78 u 0 = 1 := by simp [aux_sym_78]
theorem aux_eq_lem_4575 (u u' : Fin l → Rˣ) (v) : aux_sym_78 (u * u') v = aux_sym_78 u v * aux_sym_78 u' v := by simp [aux_sym_78, mul_zpow, Finset.prod_mul_distrib]
theorem aux_eq_lem_6988 (u : Fin l → Rˣ) (k) : aux_sym_78 u (Pi.single k 1) = u k := by
  rw [aux_sym_78, Finset.prod_eq_single k (fun b _ h => by simp [h]) (by simp)]; simp
theorem aux_sym_4035 {S : Subgroup Rˣ} (h : ∀ k, u k ∈ S) (v) : aux_sym_78 u v ∈ S := prod_mem fun k _ => zpow_mem (h k) _
theorem aux_eq_lem_4168 (ν v : Fin l → ℤ) (w : Rˣ) : aux_sym_78 (fun k => w ^ ν k) v = w ^ (v ⬝ᵥ ν) := by
  have : ∀ (s : Finset (Fin l)) (f : Fin l → ℤ), w ^ (∑ k ∈ s, f k) = ∏ k ∈ s, w ^ f k := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, _root_.zpow_add, ih]
  simp only [aux_sym_78, dotProduct, this, ← _root_.zpow_mul, mul_comm]
variable (H) in
def aux_sym_2003 (u : Fin l → Rˣ) : aux_sym_5046 n R := diagonal fun a => (aux_sym_78 u (H.wt a) : R)
theorem aux_sym_1641 (u u' : Fin l → Rˣ) : aux_sym_2003 H u * aux_sym_2003 H u' = aux_sym_2003 H (u * u') := by simp [aux_sym_2003, aux_eq_lem_4575]
theorem aux_eq_lem_4341 : aux_sym_2003 H (1 : Fin l → Rˣ) = 1 := by simp [aux_sym_2003, aux_sym_78]
theorem aux_eq_lem_13438 (u : Fin l → Rˣ) : aux_sym_2003 H u * aux_sym_2003 H u⁻¹ = 1 := by rw [aux_sym_1641, mul_inv_cancel, aux_eq_lem_4341]
theorem aux_eq_lem_8453 (ν) (w : Rˣ) : H.aux_sym_9569 ν w = aux_sym_2003 H fun k => w ^ ν k := by simp only [AuxNs4060.aux_sym_9569, aux_sym_2003, aux_eq_lem_4168]
theorem aux_sym_5469 : g ∈ T H A ↔ ∃ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) ∧ g = aux_sym_2003 H u := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold T at h
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨ν, w, a, b, rfl⟩ := h
      exact ⟨_, fun k => zpow_mem (show w ∈ A.toSubmonoid.units from ⟨a, b⟩) _, aux_eq_lem_8453 ν w⟩
    | one => exact ⟨1, fun _ => one_mem _, aux_eq_lem_4341.symm⟩
    | mul _ _ _ _ a b =>
      obtain ⟨u, a, rfl⟩ := a
      obtain ⟨v, b, rfl⟩ := b
      exact ⟨u * v, fun k => mul_mem (a k) (b k), aux_sym_1641 u v⟩
  · rintro ⟨u, h, rfl⟩
    have : ∀ s : Finset (Fin l), (diagonal fun a => ((∏ k ∈ s, u k ^ H.wt a k : Rˣ) : R)) ∈ T H A := fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using one_mem _
      | cons k s _ ih =>
        have m : H.aux_sym_9569 (Pi.single k 1) (u k) ∈ T H A := Submonoid.subset_closure ⟨Pi.single k 1, u k, (h k).1, (h k).2, rfl⟩
        convert mul_mem m ih using 1
        simp only [AuxNs4060.aux_sym_9569, diagonal_mul_diagonal, Finset.prod_cons, Units.val_mul, dotProduct_single, mul_one]
    exact this _
theorem aux_sym_10577 (u : Fin l → Rˣ) : aux_sym_2003 H u ∈ T H (⊤ : Subring R) := aux_sym_5469.2 ⟨u, fun _ => ⟨trivial, trivial⟩, rfl⟩
theorem aux_eq_lem_9142 (u : Fin l → Rˣ) (i) : aux_sym_2003 H u * ad H.L R (Pi.single i 1) = (aux_sym_78 u (H.wt i) : R) • (ad H.L R (Pi.single i 1) * aux_sym_2003 H u) := by
  rw [aux_sym_7816]; ext a b
  by_cases e : H.L.c i a b = 0
  · simp [aux_sym_2003, e]
  · simp only [aux_sym_2003, diagonal_mul, mul_diagonal, Matrix.smul_apply, H.aux_sym_8744 _ _ _ e, aux_eq_lem_11489, Units.val_mul, smul_eq_mul]; ring
theorem aux_lem_24200 (u : Fin l → Rˣ) : aux_sym_10576 H.L (aux_sym_2003 H u) := aux_lem_1673 fun i => by
  rw [aux_eq_lem_9142, aux_sym_2003, aux_eq_lem_11262, aux_sym_8511, smul_mul_assoc]

theorem aux_mem_lem_1901 {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Ψ) (ha : a ∈ A) : x H i a ∈ U H A Ψ := Submonoid.subset_closure ⟨i, h, h', a, ha, rfl⟩
theorem aux_lem_11908 (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ h_step_17131) : g ∈ U H A h_step_17131 :=
  (show U H A Ψ ≤ U H A h_step_17131 from Submonoid.closure_mono fun _ ⟨i, a, b, c⟩ => ⟨i, a, h i a b, c⟩) hg
theorem aux_mem_lem_1318 (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) : g ∈ aux_sym_10408 H Λ A ν := aux_lem_11908 hg h
theorem aux_lem_7219 (h : g ∈ T H A) : g ∈ G H Λ A := (le_sup_left : T H A ≤ T H A ⊔ U H A Λ) h
theorem aux_mem_lem_2281 {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Λ) (ha : a ∈ A) : x H i a ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (aux_mem_lem_1901 h h' ha)
theorem aux_lem_27901 (h : g ∈ aux_sym_10408 H Λ A ν) : g ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (aux_lem_11908 h fun _ _ a => a.1)
theorem aux_mem_lem_2095 {a : R} (h' : H.wt i ∈ Λ) (h : 0 < H.wt i ⬝ᵥ ν) (ha : a ∈ A) : x H i a ∈ aux_sym_10408 H Λ A ν :=
  aux_mem_lem_1901 (Ψ := {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}) (aux_sym_3209 h.ne') ⟨h', h⟩ ha
theorem aux_lem_13099 {P : aux_sym_5046 n R → Prop} (o : P 1) (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, P (x H i a))
    (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ U H A Ψ) : P g := by
  let S : Submonoid (aux_sym_5046 n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, o⟩
  have : U H A Ψ ≤ S := Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d)
  exact this h
theorem aux_lem_28196 {P : aux_sym_5046 n R → Prop} (t : ∀ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) → P (aux_sym_2003 H u))
    (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, P (x H i a)) (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ G H Λ A) : P g := by
  let S : Submonoid (aux_sym_5046 n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, by
    show P 1; rw [← aux_eq_lem_4341 (H := H)]; exact t 1 fun _ => one_mem _⟩
  have : G H Λ A ≤ S := sup_le (fun _ h => by obtain ⟨u, a, rfl⟩ := aux_sym_5469.1 h; exact t u a)
    (Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d))
  exact this h
theorem aux_sym_5971 {A' : Subring R} (k : A ≤ A') (h : g ∈ G H Λ A) : g ∈ G H Λ A' :=
  aux_lem_28196 (P := (· ∈ G H Λ A')) (fun u a => aux_lem_7219 (aux_sym_5469.2 ⟨u, fun s => ⟨k (a s).1, k (a s).2⟩, rfl⟩)) (fun _ a b _ c => aux_mem_lem_2281 a b (k c))
    (fun _ _ => mul_mem) h
theorem eq_of_submonoid_lem_2 (S : Submonoid (aux_sym_5046 n R)) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, ∃ y ∈ S, g * x H i a = y * g)
    (hu : g' ∈ U H A Ψ) : ∃ y ∈ S, g * g' = y * g :=
  aux_lem_13099 (P := fun u => ∃ y ∈ S, g * u = y * g) ⟨1, one_mem _, by simp⟩ h (fun a b ⟨y, aux_sym_2778, y2⟩ ⟨z, aux_sym_7014, aux_sym_619⟩ =>
    ⟨y * z, mul_mem aux_sym_2778 aux_sym_7014, by rw [← mul_assoc, y2, mul_assoc, aux_sym_619, mul_assoc]⟩) hu
theorem aux_lem_10361 (h : g ∈ T H A) : ∃ g' ∈ T H A, g * g' = 1 := by
  obtain ⟨u, a, rfl⟩ := aux_sym_5469.1 h
  exact ⟨_, aux_sym_5469.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩, aux_eq_lem_13438 u⟩
theorem aux_eq_lem_8999 (γ : AuxStruct77 H R) (h : H.wt i ≠ 0) (a : R) : x H i a * x H i (-a) = 1 := by rw [γ.aux_sym_9418 h, add_neg_cancel, aux_eq_lem_213]
theorem aux_eq_lem_16063 {a b a' b' : aux_sym_5046 n R} (h : a * a' = 1) (h' : b * b' = 1) : a * b * (b' * a') = 1 := by
  rw [mul_assoc, ← mul_assoc b, h', one_mul, h]
theorem aux_lem_11867 (γ : AuxStruct77 H R) (h : g ∈ U H A Ψ) : ∃ g' ∈ U H A Ψ, g * g' = 1 :=
  aux_lem_13099 (P := fun g => ∃ g' ∈ U H A Ψ, g * g' = 1) ⟨1, one_mem _, one_mul _⟩ (fun _ a b c d => ⟨_, aux_mem_lem_1901 a b (neg_mem d), aux_eq_lem_8999 γ a c⟩)
    (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, aux_eq_lem_16063 b d⟩) h
theorem aux_lem_3476 (γ : AuxStruct77 H R) (h : g ∈ G H Λ A) : ∃ g' ∈ G H Λ A, g * g' = 1 :=
  aux_lem_28196 (P := fun g => ∃ g' ∈ G H Λ A, g * g' = 1) (fun u a => ⟨_, aux_lem_7219 (aux_sym_5469.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩), aux_eq_lem_13438 u⟩)
    (fun _ a b c d => ⟨_, aux_mem_lem_2281 a b (neg_mem d), aux_eq_lem_8999 γ a c⟩) (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, aux_eq_lem_16063 b d⟩) h
theorem aux_lem_5962 (γ : AuxStruct77 H R) (h : g ∈ G H Λ A) : aux_sym_10576 H.L g :=
  aux_lem_28196 (fun u _ => aux_lem_24200 u) (fun _ a _ c _ => γ.aux_lem_11690 a c) (fun _ _ => aux_sym_10576.mul) h
theorem aux_mem_lem_1043 (h : 0 ∈ Ψ) (d : Fin n → R) : diagonal d ∈ AuxStruct242 H R Ψ := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e] using h)
theorem aux_mem_lem_1235 (h : g ∈ G H Λ A) : g ∈ AuxStruct242 H R Λ :=
  aux_lem_28196 (P := (· ∈ AuxStruct242 H R Λ)) (fun _ _ => aux_mem_lem_1043 (zero_mem Λ) _) (fun i _ b c _ => by
    show x H i c ∈ _
    rw [x, pow_two (ad H.L R (Pi.single i 1))]
    exact add_mem (add_mem (aux_mem_lem_1043 (zero_mem Λ) _) (Submodule.smul_mem _ _ (aux_mem_lem_2560 b)))
      (Submodule.smul_mem _ _ (aux_mem_lem_1909 (aux_mem_lem_2560 b) (aux_mem_lem_2560 b) fun _ a _ b => add_mem a b)))
    (fun _ _ a b => aux_mem_lem_1909 a b fun _ a _ b => add_mem a b) h
theorem aux_mem_lem_2079 (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (aux_eq_lem_7060 A h2 Λ).ge h
  exact (g a b).2

theorem AuxNs1249.tor (γ : AuxNs1249 H R) (h : aux_sym_10576 H.L g) (e : g * g' = 1) (s : g ∈ AuxStruct242 H R {0}) (ha : ∀ i, g i i ∈ A) : g ∈ T H A := by
  have s1 : ∀ a b, H.wt a ≠ H.wt b → g a b = 0 := fun a b f => s a b (sub_ne_zero.2 f)
  have s2 : ∀ a b, H.wt a ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one a b z f)
  have aux_sym_7098 : ∀ a b, H.wt b ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one b a z.symm f).symm
  have c0 : ∀ i, H.wt i = 0 → g *ᵥ Pi.single i 1 = Pi.single i 1 := fun i hi => sub_eq_zero.1 (γ.inj (by
    have d : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
      rw [aux_sym_7816]; ext a b
      by_cases f : a = b
      · simp [f]
      · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (aux_ne_zero_lem_1029 hi z).1]
    have z : ∀ a, H.wt a = 0 → H.L.c i a a = 0 := fun a f => by_contra fun z => (aux_ne_zero_lem_1029 hi z).2 f
    rw [aux_sym_6328, h.aux_eq_lem_13733 e, show g * ad H.L R (Pi.single i 1) = ad H.L R (Pi.single i 1) * g from ?_, mul_assoc, e, mul_one, sub_self]
    rw [d]; ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases f : a = b
    · rw [f, mul_comm]
    by_cases f1 : H.wt a = 0
    · by_cases f2 : H.wt b = 0
      · simp [z a f1, z b f2]
      · simp [aux_sym_7098 a b f2 f]
    · simp [s2 a b f1 f]))
  have d0 : ∀ a b, a ≠ b → g a b = 0 := fun a b f => by
    by_cases f2 : H.wt b = 0
    · simpa [f] using congrFun (c0 b f2) a
    · exact aux_sym_7098 a b f2 f
  have d1 : ∀ a, H.wt a = 0 → g a a = 1 := fun a f => by simpa using congrFun (c0 a f) a
  obtain ⟨d, rfl⟩ : ∃ d, g = diagonal d := ⟨fun a => g a a, Matrix.ext fun a b => by
    by_cases f : a = b
    · simp [f]
    · simp [f, d0 a b f]⟩
  simp only [diagonal_apply_eq] at d1 ha
  have mu : ∀ {i a b}, H.L.c i a b ≠ 0 → d a = d i * d b := fun {i a b} f => (γ.str _ _ _ f).mul_left_cancel (by
    have := h (Pi.single i 1)
    rw [aux_eq_lem_11262, aux_sym_8511, aux_sym_7816] at this
    have := congrFun (congrFun this a) b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, map_apply, diagonal_apply_eq, smul_eq_mul] at this
    linear_combination this)
  have op : ∀ {i j}, H.wt i + H.wt j = 0 → d i * d j = 1 := fun {i j} f => by
    by_cases z : H.wt i = 0
    · rw [d1 i z, d1 j (by simpa [z] using f), one_mul]
    obtain ⟨_, _, c, -⟩ := γ.aux_sym_3150 i j z f
    obtain ⟨a, k⟩ := mid c
    rw [← mu k, d1 a ((H.aux_sym_8744 _ _ _ k).trans f)]
  choose b hb using γ.aux_sym_8325.base.1
  choose o ho using aux_sym_2786 γ.aux_sym_8325
  let u : Fin l → Rˣ := fun k => ⟨d (b k), d (o (b k)), op (ho _), (mul_comm _ _).trans (op (ho _))⟩
  have aux_sym_6568 : ∀ {i j}, H.wt i + H.wt j = 0 → d i = aux_sym_78 u (H.wt i) → d j = aux_sym_78 u (H.wt j) := fun {i j} f k =>
    (aux_sym_78 u (H.wt i)).isUnit.mul_left_cancel (by rw [← Units.val_mul, ← aux_eq_lem_11489, f, aux_eq_lem_6508, ← k, op f, Units.val_one])
  have key : ∀ N : ℕ, ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 < N → d i = aux_sym_78 u (H.wt i) := fun N => by
    induction N with
    | zero => exact fun i a c => (c.not_ge (dotProduct_nonneg_of_nonneg a zero_le_one)).elim
    | succ N ih =>
      intro i a c
      by_cases z : H.wt i = 0
      · rw [d1 i z, z, aux_eq_lem_6508, Units.val_one]
      obtain ⟨_, ν, cr, -⟩ := γ.aux_sym_3150 i _ z (ho i)
      obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
        by_contra! f
        have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
        rw [cr.two] at this; omega
      have aux_sym_5336 : 0 < ν k := pos_of_mul_pos_right hk (a k)
      have aux_sym_5555 : 0 < H.wt i k := pos_of_mul_pos_left hk aux_sym_5336.le
      obtain ⟨s, hs⟩ := aux_decl_44 cr (a := b k) (by rw [hb]; simpa using aux_sym_5336)
      have e1 := H.aux_sym_8744 _ _ _ hs
      have e2 : H.wt (o s) = H.wt i - Pi.single k 1 := by rw [eq_neg_of_add_eq_zero_right (ho s), ← hb, e1]; abel
      have := aux_sym_6568 ((add_comm _ _).trans (ho s)) (ih (o s) (fun t => by
        have : 0 ≤ H.wt i t := a t
        rw [e2]
        show (0 : ℤ) ≤ H.wt i t - (Pi.single k 1 : Fin l → ℤ) t
        rw [Pi.single_apply]
        split_ifs with f
        · subst f; omega
        · omega) (by rw [e2, sub_dotProduct, single_dotProduct]; simp only [Pi.one_apply]; omega))
      exact (aux_sym_78 u (H.wt s)).isUnit.mul_right_cancel (by rw [← Units.val_mul, ← aux_eq_lem_11489, ← e1, hb, aux_eq_lem_6988, ← this, ← mu hs])
  have aux_sym_5555 : ∀ i, 0 ≤ H.wt i → d i = aux_sym_78 u (H.wt i) := fun i a => key ((H.wt i ⬝ᵥ 1).toNat + 1) i a (by omega)
  refine aux_sym_5469.2 ⟨u, fun k => ⟨ha _, ha _⟩, congrArg _ (funext fun i => (γ.aux_sym_8325.base.2 i).elim (aux_sym_5555 i) fun a => ?_)⟩
  exact aux_sym_6568 ((add_comm _ _).trans (ho i)) (aux_sym_5555 _ (by rw [eq_neg_of_add_eq_zero_right (ho i)]; exact neg_nonneg.2 a))

end aux_sym_6671.aux_sym_5566.MatrixDetNs54

namespace aux_sym_6671.aux_sym_5566
open Matrix
open aux_sym_7836 (AuxNs4060)

variable {n l : ℕ} {O : Type} [CommRing O]

def idealDef_117 (J : Ideal O) (M : aux_sym_5046 n O) : Prop := ∀ i j, M i j ∈ J
def idealDef_30 (J : Ideal O) (v : aux_sym_3583 n O) : Prop := ∀ i, v i ∈ J

section h_step_774
variable {J J' : Ideal O} {M N : aux_sym_5046 n O}
theorem aux_lem_18510 (h : idealDef_117 J M) (h' : idealDef_117 J N) : idealDef_117 J (M + N) := fun i j => by
  rw [Matrix.add_apply]; exact J.add_mem (h i j) (h' i j)
theorem aux_lem_26870 (h : idealDef_117 J M) (h' : idealDef_117 J N) : idealDef_117 J (M - N) := fun i j => by
  rw [Matrix.sub_apply]; exact J.sub_mem (h i j) (h' i j)
theorem aux_lem_10463 : idealDef_117 J (0 : aux_sym_5046 n O) := fun i j => by rw [Matrix.zero_apply]; exact J.zero_mem
theorem aux_lem_31458 (aux_sym_5952 : J ≤ J') (h : idealDef_117 J M) : idealDef_117 J' M := fun i j => aux_sym_5952 (h i j)
theorem aux_lem_27565 (h : idealDef_117 J M) (h' : idealDef_117 J' N) : idealDef_117 (J * J') (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k j)
theorem aux_lem_17828 (h' : idealDef_117 J N) : idealDef_117 J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h' k j)
theorem aux_lem_13564 (h : idealDef_117 J M) : idealDef_117 J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem aux_lem_15919 {a : O} (ha : a ∈ J) (M : aux_sym_5046 n O) : idealDef_117 J (a • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact J.mul_mem_right _ ha
theorem sum_of_list_lem_2 {L : List (aux_sym_5046 n O)} (h : ∀ M ∈ L, idealDef_117 J M) : idealDef_117 J L.sum := by
  induction L with
  | nil => exact aux_lem_10463
  | cons M L ih =>
    rw [List.sum_cons]
    exact aux_lem_18510 (h M List.mem_cons_self) (ih fun N hN => h N (List.mem_cons_of_mem _ hN))
theorem aux_lem_24741 (h : idealDef_117 J M) (v : aux_sym_3583 n O) : idealDef_30 J (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem aux_lem_9537 {v : aux_sym_3583 n O} (h : idealDef_117 J M) (h' : idealDef_30 J' v) : idealDef_30 (J * J') (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k)
end h_step_774

section X
variable (H : AuxNs4060 n l)

def auxDef_12703 (h2 : O) (i : Fin n) (a : O) : aux_sym_5046 n O :=
  1 + a • ad H.L O (Pi.single i 1) + (h2 * a ^ 2) • ad H.L O (Pi.single i 1) ^ 2
def listProdDef_2 (h2 : O) (L : List (Fin n)) (a : Fin n → O) : aux_sym_5046 n O := (L.map fun i => auxDef_12703 H h2 i (a i)).prod

variable {H} {I : Ideal O} {h2 : O}

theorem aux_lem_3831 {a : O} (ha : a ∈ I) (i : Fin n) : idealDef_117 I (auxDef_12703 H h2 i a - 1) := by
  rw [auxDef_12703, add_assoc, add_sub_cancel_left]
  exact aux_lem_18510 (aux_lem_15919 ha _) (aux_lem_15919 (I.mul_mem_left _ (I.pow_mem_of_mem ha 2 two_pos)) _)

theorem of_list_lem_56 (L : List (Fin n)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) : idealDef_117 I (listProdDef_2 H h2 L a - 1) := by
  induction L with
  | nil => simp only [listProdDef_2, List.map_nil, List.prod_nil, sub_self]; exact aux_lem_10463
  | cons i L ih =>
    simp only [listProdDef_2, List.map_cons, List.prod_cons] at ih ⊢
    rw [show auxDef_12703 H h2 i (a i) * (L.map fun i => auxDef_12703 H h2 i (a i)).prod - 1 =
      (auxDef_12703 H h2 i (a i) - 1) * (L.map fun i => auxDef_12703 H h2 i (a i)).prod + ((L.map fun i => auxDef_12703 H h2 i (a i)).prod - 1) by noncomm_ring]
    exact aux_lem_18510 (aux_lem_13564 (aux_lem_3831 (ha i) i)) ih

theorem aux_lem_11923 {a b : O} {m : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hab : a - b ∈ I ^ m) (i : Fin n) :
    idealDef_117 (I ^ (m + 1)) (auxDef_12703 H h2 i a - auxDef_12703 H h2 i b - (a - b) • ad H.L O (Pi.single i 1)) := by
  have e : auxDef_12703 H h2 i a - auxDef_12703 H h2 i b - (a - b) • ad H.L O (Pi.single i 1) =
      (h2 * (a + b) * (a - b)) • ad H.L O (Pi.single i 1) ^ 2 := by
    simp only [auxDef_12703]; module
  rw [e]
  refine aux_lem_15919 ?_ _
  rw [pow_succ, mul_comm (h2 * (a + b)) (a - b)]
  exact Ideal.mul_mem_mul hab (I.mul_mem_left _ (I.add_mem ha hb))

theorem sum_of_list_lem (L : List (Fin n)) {a b : Fin n → O} {m : ℕ} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) : idealDef_117 (I ^ (m + 1)) (listProdDef_2 H h2 L a - listProdDef_2 H h2 L b -
      (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum) := by
  induction L with
  | nil => simp only [listProdDef_2, List.map_nil, List.prod_nil, List.sum_nil, sub_self]; exact aux_lem_10463
  | cons i L ih =>
    simp only [listProdDef_2, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    set P := (L.map fun i => auxDef_12703 H h2 i (a i)).prod
    set Q := (L.map fun i => auxDef_12703 H h2 i (b i)).prod
    set S := (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum
    set X := auxDef_12703 H h2 i (a i)
    set Y := auxDef_12703 H h2 i (b i)
    set D := (a i - b i) • ad H.L O (Pi.single i 1)
    have hS : idealDef_117 (I ^ m) S := sum_of_list_lem_2 fun M hM => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
      exact aux_lem_15919 (hab j) _
    have hPQ : idealDef_117 (I ^ m) (P - Q) := by
      rw [show P - Q = (P - Q - S) + S by abel]
      exact aux_lem_18510 (aux_lem_31458 (Ideal.pow_le_pow_right m.le_succ) ih) hS
    rw [show X * P - Y * Q - (D + S) = (X - Y - D) * P + D * (P - 1) + (Y - 1) * (P - Q) + (P - Q - S) by noncomm_ring]
    refine aux_lem_18510 (aux_lem_18510 (aux_lem_18510 (aux_lem_13564 (aux_lem_11923 (ha i) (hb i) (hab i) i)) ?_) ?_) ih
    · rw [smul_mul_assoc, pow_succ]
      intro r s
      rw [Matrix.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_mul (hab i) (aux_lem_17828 (of_list_lem_56 L ha) r s)
    · rw [pow_succ']
      exact aux_lem_27565 (aux_lem_3831 (hb i) i) hPQ
end X

section AuxStruct67
variable {H : AuxNs4060 n l}

theorem aux_eq_zero_lem_1935 {k m i : Fin n} (hk : H.wt k = 0) (hm : m ≠ i) : H.L.c k m i = 0 := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (H.aux_sym_5874 k i hk)
  have := congrFun hr m
  simp [ad, Pi.single_apply, hm, mulVec, dotProduct] at this
  simpa [eq_comm] using this

theorem aux_eq_lem_15249 (x y : aux_sym_3583 n O) : ad H.L O x *ᵥ y = -(ad H.L O y *ᵥ x) := by
  ext m
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Pi.neg_apply,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [H.L.alt j k m]; push_cast; ring

theorem sum_eq_lem_584 (y : aux_sym_3583 n O) (m i : Fin n) : ad H.L O y m i = ∑ k, y k * (H.L.c k m i : O) := by
  simp [ad, Matrix.sum_apply]

theorem aux_eq_lem_5381 {y₀ : aux_sym_3583 n O} (hy : AuxStruct67 H y₀) (i : Fin n) :
    ad H.L O y₀ *ᵥ Pi.single i 1 = ad H.L O y₀ i i • Pi.single i 1 := by
  ext m
  rw [mulVec_single_one]
  by_cases hm : m = i
  · subst hm; simp
  · simp only [Pi.smul_apply, Pi.single_apply, hm, if_false, smul_eq_mul, mul_zero, transpose_apply]
    show ad H.L O y₀ m i = 0
    rw [sum_eq_lem_584]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : H.wt k = 0
    · rw [aux_eq_zero_lem_1935 hk hm]; simp
    · rw [hy k hk, zero_mul]

theorem aux_eq_lem_7012 {y₀ : aux_sym_3583 n O} (hy : AuxStruct67 H y₀) (i : Fin n) :
    ad H.L O (Pi.single i 1) *ᵥ y₀ = -(ad H.L O y₀ i i • Pi.single i 1) := by
  rw [aux_eq_lem_15249, aux_eq_lem_5381 hy]
end AuxStruct67

section aux_sym_9507
variable (H : AuxNs4060 n l)
def finsetListDef_3 : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0).toList
def auxDef_11385 (h2 : O) (y : aux_sym_3583 n O) (a : Fin n → O) : aux_sym_3583 n O := listProdDef_2 H h2 (finsetListDef_3 H) a *ᵥ y
def auxDef_5101 (h2 : O) (y₀ y : aux_sym_3583 n O) (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 then a i + Ring.inverse (ad H.L O y₀ i i) * auxDef_11385 H h2 y a i else 0
variable {H}

theorem sum_eq_of_list_lem (L : List (Fin n)) (f : Fin n → aux_sym_5046 n O) (v : aux_sym_3583 n O) :
    (L.map f).sum *ᵥ v = (L.map fun j => f j *ᵥ v).sum := by
  induction L with
  | nil => simp
  | cons j L ih => simp [add_mulVec, ih]

theorem aux_eq_lem_16234 (d : O) (M : aux_sym_5046 n O) (v : aux_sym_3583 n O) : (d • M) *ᵥ v = d • (M *ᵥ v) := by
  ext m; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem sum_ne_zero_lem_16 {y₀ : aux_sym_3583 n O} (hy : AuxStruct67 H y₀) (d : Fin n → O) :
    ((finsetListDef_3 H).map fun j => d j • ad H.L O (Pi.single j 1)).sum *ᵥ y₀ = fun i =>
      if H.wt i ≠ 0 then -(d i * ad H.L O y₀ i i) else 0 := by
  rw [sum_eq_of_list_lem]
  simp only [aux_eq_lem_16234, aux_eq_lem_7012 hy, finsetListDef_3, Finset.sum_toList]
  ext m
  simp [Finset.sum_apply, Pi.single_apply]
  split_ifs <;> simp

theorem subring_mem_of_ideal_lem (I : Ideal O) [IsAdicComplete I O] {h2 : O} (h2s : 2 * h2 = 1) (y₀ y : aux_sym_3583 n O) (hy0 : AuxStruct67 H y₀)
    (hu : ∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) (hy : ∀ i, (y - y₀) i ∈ I) :
    ∃ k ∈ H.K (⊤ : Subring O), idealDef_9 I k 1 ∧ AuxStruct67 H (k *ᵥ y) := by
  classical
  have h_step_37741 : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, auxDef_5101 H h2 y₀ y a i ∈ I := by
    intro a ha i
    simp only [auxDef_5101]
    split_ifs with hi
    · refine I.add_mem (ha i) (I.mul_mem_left _ ?_)
      have e : auxDef_11385 H h2 y a = (listProdDef_2 H h2 (finsetListDef_3 H) a - 1) *ᵥ y + (y - y₀) + y₀ := by
        simp only [auxDef_11385, sub_mulVec, one_mulVec]; abel
      rw [e, Pi.add_apply, Pi.add_apply, hy0 i hi, add_zero]
      exact I.add_mem (aux_lem_24741 (of_list_lem_56 _ ha) y i) (hy i)
    · exact I.zero_mem
  have h_step_32086 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, auxDef_5101 H h2 y₀ y a i - auxDef_5101 H h2 y₀ y b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [auxDef_5101]
    split_ifs with hi
    · set S := ((finsetListDef_3 H).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum with h_step_38171
      have hS : idealDef_117 (I ^ m) S := sum_of_list_lem_2 fun M hM => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
        exact aux_lem_15919 (hab j) _
      have e : auxDef_11385 H h2 y a - auxDef_11385 H h2 y b = (listProdDef_2 H h2 (finsetListDef_3 H) a - listProdDef_2 H h2 (finsetListDef_3 H) b - S) *ᵥ y +
          S *ᵥ (y - y₀) + S *ᵥ y₀ := by
        simp only [auxDef_11385, sub_mulVec, mulVec_sub]; abel
      have e' := congrFun e i
      simp only [Pi.sub_apply, Pi.add_apply] at e'
      have hR : ((listProdDef_2 H h2 (finsetListDef_3 H) a - listProdDef_2 H h2 (finsetListDef_3 H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i ∈ I ^ (m + 1) :=
        Ideal.add_mem _ (aux_lem_24741 (sum_of_list_lem _ ha hb hab) y i) (by rw [pow_succ]; exact aux_lem_9537 hS hy i)
      have h_step_12925 : (S *ᵥ y₀) i = -((a i - b i) * ad H.L O y₀ i i) := by
        rw [h_step_38171, sum_ne_zero_lem_16 hy0]; simp [hi]
      have hinv : Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i = 1 := Ring.inverse_mul_cancel _ (hu i hi)
      have : a i + Ring.inverse (ad H.L O y₀ i i) * auxDef_11385 H h2 y a i - (b i + Ring.inverse (ad H.L O y₀ i i) * auxDef_11385 H h2 y b i) =
          Ring.inverse (ad H.L O y₀ i i) * (((listProdDef_2 H h2 (finsetListDef_3 H) a - listProdDef_2 H h2 (finsetListDef_3 H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i) +
          (a i - b i) * (1 - Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i) := by
        have e2 : auxDef_11385 H h2 y a i = auxDef_11385 H h2 y b i + (((listProdDef_2 H h2 (finsetListDef_3 H) a - listProdDef_2 H h2 (finsetListDef_3 H) b - S) *ᵥ y) i +
          (S *ᵥ (y - y₀)) i) + -((a i - b i) * ad H.L O y₀ i i) := by rw [← h_step_12925]; linear_combination e'
        rw [e2]; ring
      rw [this, hinv, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hR
    · simp
  let sq : ℕ → Fin n → O := fun k => (auxDef_5101 H h2 y₀ y)^[k] 0
  have h_step_21530 : ∀ k, sq (k + 1) = auxDef_5101 H h2 y₀ y (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have h_step_52889 : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [h_step_21530]; exact h_step_37741 _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [h_step_21530, zero_add, pow_one]; exact I.sub_mem (h_step_37741 _ (h_step_52889 0) i) (h_step_52889 0 i)
    | succ k ih =>
      intro i
      have := h_step_32086 (k + 1) (sq (k + 1)) (sq k) (h_step_52889 _) (h_step_52889 _) ih i
      rwa [← h_step_21530 (k + 1), ← h_step_21530 k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have aux_sym_3024 : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} aux_sym_1068 => by
      rw [aux_sym_3024]; rw [← neg_sub]; exact neg_mem (hc m k aux_sym_1068 i))
    exact ⟨L, fun k => (aux_sym_3024 _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have h_step_14086 : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (h_step_52889 1 i) this
  have hfix : ∀ i, auxDef_5101 H h2 y₀ y L i = L i := by
    intro i
    rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := I) _ fun k => (aux_sym_3024 _ _ _).2 ?_
    rw [sub_zero, show auxDef_5101 H h2 y₀ y L i - L i = (auxDef_5101 H h2 y₀ y L i - auxDef_5101 H h2 y₀ y (sq k) i) + (sq (k + 1) i - L i) by
      rw [h_step_21530]; ring]
    refine add_mem (Ideal.pow_le_pow_right k.le_succ (h_step_32086 k L (sq k) h_step_14086 (h_step_52889 k) (fun j => ?_) i))
      (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
    rw [← neg_sub]; exact neg_mem (hL j k)
  refine ⟨listProdDef_2 H h2 (finsetListDef_3 H) L, ?_, fun i j => of_list_lem_56 _ h_step_14086 i j, fun i hi => ?_⟩
  · refine Submonoid.list_prod_mem _ fun g hg => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have hj' : H.wt j ≠ 0 := by simpa [finsetListDef_3] using hj
    exact Submonoid.subset_closure (Or.inr ⟨j, hj', L j, trivial, h2, h2s, rfl⟩)
  · have h := hfix i
    simp only [auxDef_5101, hi, ne_eq, not_false_eq_true, if_true, add_eq_left] at h
    have h' := congrArg (ad H.L O y₀ i i * ·) h
    simp only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hu i hi), one_mul] at h'
    exact h'
end aux_sym_9507

section h_step_38337
open aux_sym_6671.L aux_sym_6671.aux_sym_5566.MatrixDetNs54
variable {H : AuxNs4060 n l}

theorem eq_of_ideal_lem_33 (I : Ideal O) [IsAdicComplete I O] (Φ : (Fin n → O) → Fin n → O)
    (h_step_37741 : ∀ a, (∀ i, a i ∈ I) → ∀ i, Φ a i ∈ I)
    (h_step_32086 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, Φ a i - Φ b i ∈ I ^ (m + 1)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ Φ L = L := by
  let sq : ℕ → Fin n → O := fun k => Φ^[k] 0
  have h_step_21530 : ∀ k, sq (k + 1) = Φ (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have h_step_52889 : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [h_step_21530]; exact h_step_37741 _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [h_step_21530, zero_add, pow_one]; exact I.sub_mem (h_step_37741 _ (h_step_52889 0) i) (h_step_52889 0 i)
    | succ k ih =>
      intro i
      have := h_step_32086 (k + 1) (sq (k + 1)) (sq k) (h_step_52889 _) (h_step_52889 _) ih i
      rwa [← h_step_21530 (k + 1), ← h_step_21530 k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have aux_sym_3024 : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} aux_sym_1068 => by
      rw [aux_sym_3024]; rw [← neg_sub]; exact neg_mem (hc m k aux_sym_1068 i))
    exact ⟨L, fun k => (aux_sym_3024 _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have h_step_14086 : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (h_step_52889 1 i) this
  refine ⟨L, h_step_14086, funext fun i => ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := I) _ fun k => (aux_sym_3024 _ _ _).2 ?_
  rw [sub_zero, show Φ L i - L i = (Φ L i - Φ (sq k) i) + (sq (k + 1) i - L i) by rw [h_step_21530]; ring]
  refine add_mem (Ideal.pow_le_pow_right k.le_succ (h_step_32086 k L (sq k) h_step_14086 (h_step_52889 k) (fun j => ?_) i))
    (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
  rw [← neg_sub]; exact neg_mem (hL j k)

theorem eq_of_list_lem_30 (γ : AuxStruct77 H O) (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0) (a : Fin n → O) :
    listProdDef_2 H (Ring.inverse 2) L a * listProdDef_2 H (Ring.inverse 2) L.reverse (-a) = 1 := by
  induction L with
  | nil => simp [listProdDef_2]
  | cons i L ih =>
    have hx : auxDef_12703 H (Ring.inverse 2) i (a i) * auxDef_12703 H (Ring.inverse 2) i ((-a) i) = 1 :=
      aux_eq_lem_8999 γ (hL i List.mem_cons_self) (a i)
    have ih' := ih fun j hj => hL j (List.mem_cons_of_mem _ hj)
    simp only [listProdDef_2, List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at ih' ⊢
    rw [mul_assoc, ← mul_assoc (List.prod _), ih', one_mul, hx]

theorem subring_mem_of_list_lem {Λ : AuxStruct24 l} (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0 ∧ H.wt i ∈ Λ) (a : Fin n → O) :
    listProdDef_2 H (Ring.inverse 2) L a ∈ G H Λ (⊤ : Subring O) := by
  refine Submonoid.list_prod_mem _ fun g hg => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
  exact aux_mem_lem_2281 (hL j hj).1 (hL j hj).2 (Subring.mem_top _)

theorem aux_eq_zero_lem_1622 {j k : Fin n} (h : H.wt j + H.wt k ≠ 0) : aux_sym_6671.aux_sym_9261 H.L O j k = 0 := by
  have : (H.L.c j * H.L.c k).trace = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_contra aux_sym_8036
    have h1 := H.aux_sym_8744 j b a (left_ne_zero_of_mul aux_sym_8036)
    have h2 := H.aux_sym_8744 k a b (right_ne_zero_of_mul aux_sym_8036)
    exact h (funext fun t => by
      have e1 := congrFun h1 t
      have e2 := congrFun h2 t
      simp only [Pi.add_apply, Pi.zero_apply] at e1 e2 ⊢
      omega)
  simp [aux_sym_6671.aux_sym_9261, this]

theorem trace_eq_lem_52 (j k : Fin n) : (ad H.L O (Pi.single j 1) * ad H.L O (Pi.single k 1)).trace = aux_sym_6671.aux_sym_9261 H.L O j k := by
  rw [← trace_eq_lem_82, single_one_dotProduct, mulVec_single_one]; rfl

theorem trace_eq_zero_lem_18 {k : Fin n} (hk : H.wt k ≠ 0) (v : Fin n → O) : (diagonal v * ad H.L O (Pi.single k 1)).trace = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, aux_sym_7816, Matrix.map_apply]
  by_cases h : H.L.c k a a = 0
  · rw [h, Int.cast_zero, mul_zero]
  · exact absurd (by have := congrFun (H.aux_sym_8744 k a a h); funext t; have := congrFun (H.aux_sym_8744 k a a h) t; simp only [Pi.add_apply] at this; simp only [Pi.zero_apply]; omega) hk

theorem of_ideal_lem_3 {J : Ideal O} {v : aux_sym_3583 n O} (h : idealDef_30 J v) (A : aux_sym_5046 n O) : idealDef_30 J (A *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h k)

theorem of_ideal_lem_19 {J : Ideal O} {v : aux_sym_3583 n O} (h : idealDef_30 J v) : idealDef_117 J (ad H.L O v) := fun i j => by
  rw [sum_eq_lem_584]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h k)

theorem trace_mem_of_ideal_lem {J : Ideal O} {M : aux_sym_5046 n O} (h : idealDef_117 J M) : M.trace ∈ J :=
  Ideal.sum_mem _ fun a _ => h a a

theorem exists_of_ideal_lem_3 (γ : AuxStruct77 H O) {J J' : Ideal O} {Y : aux_sym_5046 n O} (hY : idealDef_117 J Y)
    (hd : ∀ j, idealDef_117 J' (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y))) :
    ∃ w : aux_sym_3583 n O, idealDef_30 J w ∧ idealDef_117 J' (Y - ad H.L O w) := by
  have aux_sym_6395 : IsUnit (aux_sym_6671.aux_sym_9261 H.L O).det := γ.aux_sym_9261
  set v : aux_sym_3583 n O := fun j => (ad H.L O (Pi.single j 1) * Y).trace
  set y := (aux_sym_6671.aux_sym_9261 H.L O)⁻¹ *ᵥ v
  have hy : aux_sym_6671.aux_sym_9261 H.L O *ᵥ y = v := by rw [mulVec_mulVec, mul_nonsing_inv _ aux_sym_6395, one_mulVec]
  have h_step_4865 : idealDef_30 J v := fun j => trace_mem_of_ideal_lem (aux_lem_17828 hY)
  refine ⟨y, of_ideal_lem_3 h_step_4865 _, ?_⟩
  have h1 : ∀ w, (ad H.L O w * (Y - ad H.L O y)).trace = 0 := fun w => by
    rw [mul_sub, trace_sub, ← trace_eq_lem_82, hy, aux_eq_lem_13733, Finset.sum_mul, trace_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  set D := Y - ad H.L O y
  intro a i
  have hcol : idealDef_30 J' (aux_sym_6671.aux_sym_9261 H.L O *ᵥ (D *ᵥ Pi.single i 1)) := fun j => by
    have key : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D)).trace = 0 := by
      have := h1 (ad H.L O (Pi.single i 1) *ᵥ Pi.single j 1)
      rw [aux_eq_lem_5927] at this
      have e1 : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1))).trace =
          (ad H.L O (Pi.single i 1) * ad H.L O (Pi.single j 1) * D).trace := by
        rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
      rw [mul_sub, trace_sub, e1, ← mul_assoc, ← trace_sub, ← sub_mul]
      exact this
    have e2 : ad H.L O (D *ᵥ Pi.single i 1) = (ad H.L O (Y *ᵥ Pi.single i 1) - (Y * ad H.L O (Pi.single i 1) -
        ad H.L O (Pi.single i 1) * Y)) + (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D) := by
      simp only [D, sub_mulVec, aux_sym_6328, aux_eq_lem_5927]; noncomm_ring
    rw [← single_one_dotProduct j (_ *ᵥ _), trace_eq_lem_82, e2, mul_add, trace_add, key, add_zero]
    exact trace_mem_of_ideal_lem (aux_lem_17828 (hd i))
  have : D *ᵥ Pi.single i 1 = (aux_sym_6671.aux_sym_9261 H.L O)⁻¹ *ᵥ (aux_sym_6671.aux_sym_9261 H.L O *ᵥ (D *ᵥ Pi.single i 1)) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ aux_sym_6395, one_mulVec]
  have h2 := of_ideal_lem_3 hcol (aux_sym_6671.aux_sym_9261 H.L O)⁻¹ a
  rw [← this, mulVec_single_one] at h2
  exact h2
end h_step_38337

section h_step_21570
open aux_sym_6671.L aux_sym_6671.aux_sym_5566.MatrixDetNs54
variable (H : AuxNs4060 n l) (Λ : AuxStruct24 l)

open Classical in
def finsetListDef_6 : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0 ∧ H.wt i ∈ Λ).toList

theorem aux_sym_3932 (i : Fin n) : i ∈ finsetListDef_6 H Λ ↔ H.wt i ≠ 0 ∧ H.wt i ∈ Λ := by
  classical
  simp [finsetListDef_6]

variable (u₀ : Fin l → Oˣ) (g : aux_sym_5046 n O) (op : Fin n → Fin n)
def auxDef_7642 (a : Fin n → O) : aux_sym_5046 n O :=
  listProdDef_2 H (Ring.inverse 2) (finsetListDef_6 H Λ) a * g * listProdDef_2 H (Ring.inverse 2) (finsetListDef_6 H Λ).reverse (-a)
def traceDef_6 (M : aux_sym_5046 n O) (i : Fin n) : O :=
  Ring.inverse (aux_sym_6671.aux_sym_9261 H.L O i (op i)) * ((aux_sym_2003 H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace
open Classical in
def auxDef_12618 (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 ∧ H.wt i ∈ Λ then
    a i - Ring.inverse (((aux_sym_78 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * traceDef_6 H u₀ op (auxDef_7642 H Λ g a) i else 0

variable {H Λ u₀ g op} {I : Ideal O}

theorem sum_eq_of_list_lem_8 (L : List (Fin n)) (a b : Fin n → O) :
    (L.map fun j => ((-a) j - (-b) j) • ad H.L O (Pi.single j 1)).sum = -(L.map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons, ih, Pi.neg_apply, neg_add]
    congr 1
    rw [← neg_smul]; congr 1; ring

theorem aux_eq_lem_11617 (u : Fin l → Oˣ) : aux_sym_2003 H u⁻¹ * aux_sym_2003 H u = 1 := by
  rw [aux_sym_1641, inv_mul_cancel, aux_eq_lem_4341]

theorem aux_lem_21428 (hg : idealDef_117 I (g - aux_sym_2003 H u₀)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) :
    idealDef_117 I (auxDef_7642 H Λ g a - aux_sym_2003 H u₀) := by
  set k := listProdDef_2 H (Ring.inverse 2) (finsetListDef_6 H Λ) a
  set k' := listProdDef_2 H (Ring.inverse 2) (finsetListDef_6 H Λ).reverse (-a)
  have h1 : idealDef_117 I (k - 1) := of_list_lem_56 _ ha
  have h2 : idealDef_117 I (k' - 1) := of_list_lem_56 _ fun i => neg_mem (ha i)
  rw [auxDef_7642, show k * g * k' - aux_sym_2003 H u₀ = (k - 1) * g * k' + (g - aux_sym_2003 H u₀) * k' + aux_sym_2003 H u₀ * (k' - 1) by noncomm_ring]
  exact aux_lem_18510 (aux_lem_18510 (aux_lem_13564 (aux_lem_13564 h1)) (aux_lem_13564 hg)) (aux_lem_17828 h2)

theorem sum_lem_161 (hg : idealDef_117 I (g - aux_sym_2003 H u₀)) {m : ℕ} {a b : Fin n → O} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) :
    idealDef_117 (I ^ (m + 1)) (auxDef_7642 H Λ g a - auxDef_7642 H Λ g b - (((finsetListDef_6 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * aux_sym_2003 H u₀ -
      aux_sym_2003 H u₀ * ((finsetListDef_6 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum)) := by
  set S := ((finsetListDef_6 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum
  set aux_sym_5702 := listProdDef_2 H (Ring.inverse 2) (finsetListDef_6 H Λ) a
  set aux_sym_1352 := listProdDef_2 H (Ring.inverse 2) (finsetListDef_6 H Λ) b
  set ka' := listProdDef_2 H (Ring.inverse 2) (finsetListDef_6 H Λ).reverse (-a)
  set kb' := listProdDef_2 H (Ring.inverse 2) (finsetListDef_6 H Λ).reverse (-b)
  set t₀ := aux_sym_2003 H u₀
  have hS : idealDef_117 (I ^ m) S := sum_of_list_lem_2 fun M hM => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
    exact aux_lem_15919 (hab j) _
  have d1 : idealDef_117 (I ^ (m + 1)) (aux_sym_5702 - aux_sym_1352 - S) := sum_of_list_lem _ ha hb hab
  have d2 : idealDef_117 (I ^ (m + 1)) (ka' - kb' - -S) := by
    have := sum_of_list_lem (h2 := Ring.inverse 2) (H := H) (finsetListDef_6 H Λ).reverse (a := -a) (b := -b) (fun i => neg_mem (ha i))
      (fun i => neg_mem (hb i)) (fun i => by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]; rw [← neg_sub]; exact neg_mem (hab i))
    rwa [sum_eq_of_list_lem_8, List.map_reverse, List.sum_reverse] at this
  have hD : idealDef_117 (I ^ m) (ka' - kb') := by
    rw [show ka' - kb' = (ka' - kb' - -S) + -S by abel]
    exact aux_lem_18510 (aux_lem_31458 (Ideal.pow_le_pow_right m.le_succ) d2) (by
      rw [← zero_sub]; exact aux_lem_26870 aux_lem_10463 hS)
  have h_step_52356 : idealDef_117 I (ka' - 1) := of_list_lem_56 _ fun i => neg_mem (ha i)
  have aux_sym_8713 : idealDef_117 I (aux_sym_1352 - 1) := of_list_lem_56 _ hb
  rw [auxDef_7642, auxDef_7642]
  rw [show aux_sym_5702 * g * ka' - aux_sym_1352 * g * kb' - (S * t₀ - t₀ * S) = (aux_sym_5702 - aux_sym_1352 - S) * g * ka' + S * (g - t₀) * ka' +
      S * t₀ * (ka' - 1) + (aux_sym_1352 - 1) * g * (ka' - kb') + (g - t₀) * (ka' - kb') + t₀ * (ka' - kb' - -S) by noncomm_ring]
  refine aux_lem_18510 (aux_lem_18510 (aux_lem_18510 (aux_lem_18510 (aux_lem_18510 ?_ ?_) ?_) ?_) ?_) (aux_lem_17828 d2)
  · exact aux_lem_13564 (aux_lem_13564 d1)
  · rw [pow_succ]; exact aux_lem_13564 (aux_lem_27565 hS hg)
  · rw [pow_succ]; exact aux_lem_27565 (aux_lem_13564 hS) h_step_52356
  · rw [pow_succ']; exact aux_lem_27565 (aux_lem_13564 aux_sym_8713) hD
  · rw [pow_succ']; exact aux_lem_27565 hg hD

theorem aux_eq_lem_2025 {i j : Fin n} (hi : H.wt i ≠ 0) (h : H.wt j + H.wt (op i) = 0) (aux_sym_9255 : H.wt i + H.wt (op i) = 0) : j = i :=
  H.one j i (by rw [eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left aux_sym_9255]) (by
    rw [eq_neg_of_add_eq_zero_left h, ← eq_neg_of_add_eq_zero_left aux_sym_9255]; exact hi)

theorem trace_sum_lem (aux_sym_9255 : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n}
    (d : Fin n → O) (h_step_52682 : i ∈ finsetListDef_6 H Λ) :
    ((aux_sym_2003 H u₀⁻¹ * (((finsetListDef_6 H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum * aux_sym_2003 H u₀ -
      aux_sym_2003 H u₀ * ((finsetListDef_6 H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum)) * ad H.L O (Pi.single (op i) 1)).trace =
      d i * ((((aux_sym_78 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * aux_sym_6671.aux_sym_9261 H.L O i (op i)) := by
  classical
  have aux_sym_8999 : H.wt i ≠ 0 := ((aux_sym_3932 H Λ i).1 h_step_52682).1
  have e1 : ∀ j, aux_sym_2003 H u₀⁻¹ * (ad H.L O (Pi.single j 1) * aux_sym_2003 H u₀) = ((aux_sym_78 u₀⁻¹ (H.wt j) : Oˣ) : O) • ad H.L O (Pi.single j 1) := by
    intro j
    rw [← mul_assoc, aux_eq_lem_9142, smul_mul_assoc, mul_assoc, aux_eq_lem_11617, mul_one]
  have e2 : ∀ j, ((aux_sym_2003 H u₀⁻¹ * (ad H.L O (Pi.single j 1) * aux_sym_2003 H u₀ - aux_sym_2003 H u₀ * ad H.L O (Pi.single j 1))) *
      ad H.L O (Pi.single (op i) 1)).trace = (((aux_sym_78 u₀⁻¹ (H.wt j) : Oˣ) : O) - 1) * aux_sym_6671.aux_sym_9261 H.L O j (op i) := by
    intro j
    rw [mul_sub, e1, ← mul_assoc, aux_eq_lem_11617, one_mul, sub_mul, trace_sub, smul_mul_assoc, trace_smul, trace_eq_lem_52,
      smul_eq_mul]
    ring
  simp only [finsetListDef_6, Finset.sum_map_toList]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, trace_sum]
  rw [Finset.sum_eq_single i]
  · rw [show d i • ad H.L O (Pi.single i 1) * aux_sym_2003 H u₀ - aux_sym_2003 H u₀ * (d i • ad H.L O (Pi.single i 1)) =
      d i • (ad H.L O (Pi.single i 1) * aux_sym_2003 H u₀ - aux_sym_2003 H u₀ * ad H.L O (Pi.single i 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul]
  · intro j _ hj
    rw [show d j • ad H.L O (Pi.single j 1) * aux_sym_2003 H u₀ - aux_sym_2003 H u₀ * (d j • ad H.L O (Pi.single j 1)) =
      d j • (ad H.L O (Pi.single j 1) * aux_sym_2003 H u₀ - aux_sym_2003 H u₀ * ad H.L O (Pi.single j 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul,
      aux_eq_zero_lem_1622 (fun h => hj (aux_eq_lem_2025 aux_sym_8999 h (aux_sym_9255 i))), mul_zero, mul_zero]
  · intro h; exact absurd (by simpa using (aux_sym_3932 H Λ i).1 h_step_52682) h
end h_step_21570

section h_step_20560
open aux_sym_6671.L aux_sym_6671.aux_sym_5566.MatrixDetNs54
variable {H : AuxNs4060 n l} {Λ : AuxStruct24 l} {u₀ : Fin l → Oˣ} {g : aux_sym_5046 n O} {op : Fin n → Fin n} {I : Ideal O}

theorem trace_eq_zero_lem_8 [IsAdicComplete I O] (aux_sym_9255 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (aux_sym_6671.aux_sym_9261 H.L O i (op i)))
    (hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((aux_sym_78 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1))
    (hg : idealDef_117 I (g - aux_sym_2003 H u₀)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ ∀ i ∈ finsetListDef_6 H Λ,
      ((aux_sym_2003 H u₀⁻¹ * auxDef_7642 H Λ g L - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0 := by
  classical
  have hz : ∀ M : aux_sym_5046 n O, aux_sym_2003 H u₀⁻¹ * M - 1 = aux_sym_2003 H u₀⁻¹ * (M - aux_sym_2003 H u₀) := fun M => by rw [mul_sub, aux_eq_lem_11617]
  have h_step_37741 : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, auxDef_12618 H Λ u₀ g op a i ∈ I := by
    intro a ha i
    simp only [auxDef_12618]
    split_ifs with hi
    · refine I.sub_mem (ha i) (I.mul_mem_left _ (I.mul_mem_left _ ?_))
      rw [hz]
      exact trace_mem_of_ideal_lem (aux_lem_13564 (aux_lem_17828 (aux_lem_21428 hg ha)))
    · exact I.zero_mem
  have h_step_32086 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, auxDef_12618 H Λ u₀ g op a i - auxDef_12618 H Λ u₀ g op b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [auxDef_12618]
    split_ifs with hi
    · have hR := sum_lem_161 (Λ := Λ) hg ha hb hab
      have aux_sym_8385 := trace_sum_lem (Λ := Λ) (u₀ := u₀) aux_sym_9255 (fun j => a j - b j) ((aux_sym_3932 H Λ i).2 hi)
      beta_reduce at aux_sym_8385
      have hr := trace_mem_of_ideal_lem (aux_lem_13564 (N := ad H.L O (Pi.single (op i) 1)) (aux_lem_17828 (M := aux_sym_2003 H u₀⁻¹) hR))
      set χ := ((aux_sym_78 u₀⁻¹ (H.wt i) : Oˣ) : O)
      set κ := aux_sym_6671.aux_sym_9261 H.L O i (op i)
      have key : traceDef_6 H u₀ op (auxDef_7642 H Λ g a) i - traceDef_6 H u₀ op (auxDef_7642 H Λ g b) i = Ring.inverse κ *
          (((aux_sym_2003 H u₀⁻¹ * (auxDef_7642 H Λ g a - auxDef_7642 H Λ g b - (((finsetListDef_6 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * aux_sym_2003 H u₀ -
            aux_sym_2003 H u₀ * ((finsetListDef_6 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
            (a i - b i) * ((χ - 1) * κ)) := by
        rw [← aux_sym_8385]
        simp only [traceDef_6, mul_sub, sub_mul, trace_sub]
        ring
      have e : a i - Ring.inverse (χ - 1) * traceDef_6 H u₀ op (auxDef_7642 H Λ g a) i -
          (b i - Ring.inverse (χ - 1) * traceDef_6 H u₀ op (auxDef_7642 H Λ g b) i) =
          -(Ring.inverse (χ - 1) * Ring.inverse κ) * ((aux_sym_2003 H u₀⁻¹ * (auxDef_7642 H Λ g a - auxDef_7642 H Λ g b -
            (((finsetListDef_6 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * aux_sym_2003 H u₀ -
            aux_sym_2003 H u₀ * ((finsetListDef_6 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
          (a i - b i) * (1 - (Ring.inverse (χ - 1) * (χ - 1)) * (Ring.inverse κ * κ)) := by
        linear_combination (-Ring.inverse (χ - 1)) * key
      rw [e, Ring.inverse_mul_cancel _ (hχ i hi.1 hi.2), Ring.inverse_mul_cancel _ (hκ i hi.1), mul_one, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hr
    · simp
  obtain ⟨L, hL, hfix⟩ := eq_of_ideal_lem_33 I (auxDef_12618 H Λ u₀ g op) h_step_37741 h_step_32086
  refine ⟨L, hL, fun i hi => ?_⟩
  have hi' := (aux_sym_3932 H Λ i).1 hi
  have h0 := congrFun hfix i
  simp only [auxDef_12618, hi', ne_eq, not_false_eq_true, and_self, if_true, sub_eq_self] at h0
  have h1 : traceDef_6 H u₀ op (auxDef_7642 H Λ g L) i = 0 := by
    have := congrArg ((((aux_sym_78 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * ·) h0
    simpa only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hχ i hi'.1 hi'.2), one_mul] using this
  have h2 := congrArg (aux_sym_6671.aux_sym_9261 H.L O i (op i) * ·) h1
  simpa only [traceDef_6, mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi'.1), one_mul] using h2
end h_step_20560

section h_step_45564
open aux_sym_6671.L aux_sym_6671.aux_sym_5566.MatrixDetNs54
variable {H : AuxNs4060 n l} {Λ : AuxStruct24 l} {I : Ideal O}

theorem aux_eq_zero_lem_2122 (σ : Std H) : ∃ aux_sym_3795 : Fin n → Fin l → ℤ, ∀ j, H.wt j = 0 → ∀ a, H.L.c j a a = H.wt a ⬝ᵥ aux_sym_3795 j := by
  choose b hb using σ.base.1
  refine ⟨fun j k => H.L.c j (b k) (b k), fun j hj a => ?_⟩
  obtain ⟨t, ht⟩ := σ.aux_sym_378 (y := (Pi.single j 1 : aux_sym_3583 n ℝ)) (fun i hi => by
    rw [Pi.single_apply, if_neg (fun e : i = j => hi (by rw [e]; exact hj))])
  have hd : ∀ a, ((H.L.c j a a : ℤ) : ℝ) = ∑ k, (H.wt a k : ℝ) * t k := fun a => by
    have := congrFun (congrFun ht a) a
    rw [aux_sym_7816, Matrix.map_apply] at this
    rw [this]; simp [aux_sym_92, dotProduct]
  have aux_sym_3163 : ∀ k, t k = ((H.L.c j (b k) (b k) : ℤ) : ℝ) := fun k => by
    rw [hd, hb]; simp [Pi.single_apply]
  apply Int.cast_injective (α := ℝ)
  rw [hd]; simp [dotProduct, aux_sym_3163]

theorem mem_of_ideal_lem_52 {J : Ideal O} {τ : O} (hτ : τ ∈ J) (v : Oˣ) (aux_sym_6589 : (v : O) = 1 + τ) (z : ℤ) :
    ((v ^ z : Oˣ) : O) - (1 + (z : O) * τ) ∈ J * J := by
  have hB : ((v⁻¹ : Oˣ) : O) * (1 + τ) = 1 := by rw [← aux_sym_6589, Units.inv_mul]
  have aux_sym_4104 : ((v⁻¹ : Oˣ) : O) - (1 - τ) = ((v⁻¹ : Oˣ) : O) * (τ * τ) := by linear_combination (1 - τ) * hB
  have h_step_35642 : τ * τ ∈ J * J := Ideal.mul_mem_mul hτ hτ
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, Units.val_mul, aux_sym_6589]
    convert_to (((v ^ (k : ℤ) : Oˣ) : O) - (1 + ((k : ℤ) : O) * τ)) * (1 + τ) + ((k : ℤ) : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    exact add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ h_step_35642)
  | pred k ih =>
    rw [_root_.zpow_sub_one, Units.val_mul]
    convert_to (((v ^ (-(k : ℤ)) : Oˣ) : O) - (1 + ((-(k : ℤ) : ℤ) : O) * τ)) * ((v⁻¹ : Oˣ) : O) +
      (1 - (k : O) * τ) * (((v⁻¹ : Oˣ) : O) - (1 - τ)) + (k : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    rw [aux_sym_4104]
    exact add_mem (add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ h_step_35642)))
      (Ideal.mul_mem_left _ _ h_step_35642)

theorem sum_mem_of_ideal_lem {J : Ideal O} {τ : Fin l → O} (hτ : ∀ k, τ k ∈ J) (v : Fin l → Oˣ) (aux_sym_6589 : ∀ k, (v k : O) = 1 + τ k)
    (z : Fin l → ℤ) : ((aux_sym_78 v z : Oˣ) : O) - (1 + ∑ k, (z k : O) * τ k) ∈ J * J := by
  classical
  have : ∀ s : Finset (Fin l), ((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k) ∈ J * J := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, Units.val_mul]
      have hb : ∑ k ∈ s, (z k : O) * τ k ∈ J := Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hτ k)
      convert_to (((v k ^ z k : Oˣ) : O) - (1 + (z k : O) * τ k)) * ((∏ k ∈ s, v k ^ z k : Oˣ) : O) +
        (1 + (z k : O) * τ k) * (((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k)) +
        ((z k : O) * τ k) * (∑ k ∈ s, (z k : O) * τ k) ∈ J * J using 1
      · ring
      exact add_mem (add_mem (Ideal.mul_mem_right _ _ (mem_of_ideal_lem_52 (hτ k) (v k) (aux_sym_6589 k) (z k))) (Ideal.mul_mem_left _ _ ih))
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (hτ k)) hb)
  exact this Finset.univ

theorem aux_eq_lem_11132 (v : Fin l → Oˣ) : aux_sym_2003 H v - 1 = diagonal fun a => ((aux_sym_78 v (H.wt a) : Oˣ) : O) - 1 := by
  rw [aux_sym_2003, ← diagonal_one, diagonal_sub]

theorem trace_eq_lem_64 {op : Fin n → Fin n} (aux_sym_9255 : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n} (hi : H.wt i ≠ 0) (w : aux_sym_3583 n O) :
    (ad H.L O w * ad H.L O (Pi.single (op i) 1)).trace = w i * aux_sym_6671.aux_sym_9261 H.L O i (op i) := by
  classical
  rw [aux_eq_lem_13733, Finset.sum_mul, trace_sum, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, trace_smul, trace_eq_lem_52, smul_eq_mul]
  · intro j _ hj
    rw [smul_mul_assoc, trace_smul, trace_eq_lem_52, aux_eq_zero_lem_1622 (fun h => hj (aux_eq_lem_2025 hi h (aux_sym_9255 i))), smul_zero]
  · simp

theorem exists_of_trace_subring_lem [IsAdicComplete I O] (γ : AuxNs1249 H O) {op : Fin n → Fin n} (aux_sym_9255 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (aux_sym_6671.aux_sym_9261 H.L O i (op i))) {u₀ : Fin l → Oˣ} {M : aux_sym_5046 n O}
    (hM : M ∈ G H Λ (⊤ : Subring O))
    (aux_sym_6778 : ∀ i ∈ finsetListDef_6 H Λ, ((aux_sym_2003 H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0)
    {m : ℕ} {u₁ : Fin l → Oˣ} (h1 : idealDef_117 I (aux_sym_2003 H u₁ - aux_sym_2003 H u₀)) (h2 : idealDef_117 (I ^ (m + 1)) (M - aux_sym_2003 H u₁)) :
    ∃ aux_sym_2424 : Fin l → Oˣ, idealDef_117 I (aux_sym_2003 H aux_sym_2424 - aux_sym_2003 H u₀) ∧ idealDef_117 (I ^ (m + 1 + 1)) (M - aux_sym_2003 H aux_sym_2424) := by
  classical
  set J := I ^ (m + 1) with aux_sym_5952
  have hJI : J ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero m)
  have h_step_16957 : J * J ≤ I ^ (m + 1 + 1) := by rw [aux_sym_5952, ← pow_add]; exact Ideal.pow_le_pow_right (by omega)
  set N := aux_sym_2003 H u₁⁻¹ * M with hN
  set Y := N - 1 with h_step_47949
  have hMN : M = aux_sym_2003 H u₁ * N := by rw [hN, ← mul_assoc, aux_eq_lem_13438, one_mul]
  have h_step_21492 : N = 1 + Y := by rw [h_step_47949]; abel
  have h_step_41074 : N ∈ G H Λ (⊤ : Subring O) := mul_mem (aux_lem_7219 (aux_sym_10577 _)) hM
  have hY : idealDef_117 J Y := by
    rw [show Y = aux_sym_2003 H u₁⁻¹ * (M - aux_sym_2003 H u₁) by rw [h_step_47949, hN, mul_sub, aux_eq_lem_11617]]
    exact aux_lem_17828 h2
  have h_step_22721 : aux_sym_10576 H.L N := aux_lem_5962 γ.toAuxStruct77 h_step_41074
  have hd : ∀ j, idealDef_117 (J * J) (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y)) := by
    intro j
    have hN1 := h_step_22721 (Pi.single j 1)
    rw [h_step_21492, add_mulVec, one_mulVec, aux_sym_5935] at hN1
    rw [show ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y) =
      -((1 + Y) * ad H.L O (Pi.single j 1) - (ad H.L O (Pi.single j 1) + ad H.L O (Y *ᵥ Pi.single j 1)) * (1 + Y)) -
        ad H.L O (Y *ᵥ Pi.single j 1) * Y by noncomm_ring, hN1, sub_self, neg_zero, zero_sub, ← zero_sub]
    exact aux_lem_26870 aux_lem_10463 (aux_lem_27565 (of_ideal_lem_19 (aux_lem_24741 hY _)) hY)
  obtain ⟨w, hw, h_step_35996⟩ := exists_of_ideal_lem_3 γ.toAuxStruct77 hY hd
  have h_step_15392 : idealDef_117 (I ^ (m + 1 + 1)) (Y - ad H.L O w) := aux_lem_31458 h_step_16957 h_step_35996
  have aux_sym_1538 : idealDef_117 I (aux_sym_2003 H (u₀⁻¹ * u₁) - 1) := by
    rw [show aux_sym_2003 H (u₀⁻¹ * u₁) - 1 = aux_sym_2003 H u₀⁻¹ * (aux_sym_2003 H u₁ - aux_sym_2003 H u₀) by rw [mul_sub, aux_eq_lem_11617, aux_sym_1641]]
    exact aux_lem_17828 h1
  have hwr : ∀ i, H.wt i ≠ 0 → w i ∈ I ^ (m + 1 + 1) := by
    intro i hi
    have h_step_23869 : H.wt (op i) ≠ 0 := fun e => hi (by simpa [e] using aux_sym_9255 i)
    by_cases hΛ : H.wt i ∈ Λ
    · have h0 := aux_sym_6778 i ((aux_sym_3932 H Λ i).2 ⟨hi, hΛ⟩)
      set E := ad H.L O (Pi.single (op i) 1)
      have e1 : aux_sym_2003 H u₀⁻¹ * M - 1 = (aux_sym_2003 H (u₀⁻¹ * u₁) - 1) + (aux_sym_2003 H (u₀⁻¹ * u₁) - 1) * Y + (Y - ad H.L O w) + ad H.L O w := by
        rw [hMN, h_step_21492, ← aux_sym_1641]; noncomm_ring
      rw [e1, add_mul, add_mul, add_mul, trace_add, trace_add, trace_add, trace_eq_lem_64 aux_sym_9255 hi] at h0
      rw [aux_eq_lem_11132 (H := H) (u₀⁻¹ * u₁), trace_eq_zero_lem_18 h_step_23869, zero_add] at h0
      rw [← aux_eq_lem_11132 (H := H) (u₀⁻¹ * u₁)] at h0
      have hx : w i * aux_sym_6671.aux_sym_9261 H.L O i (op i) ∈ I ^ (m + 1 + 1) := by
        rw [show w i * aux_sym_6671.aux_sym_9261 H.L O i (op i) = -(((aux_sym_2003 H (u₀⁻¹ * u₁) - 1) * Y * E).trace + ((Y - ad H.L O w) * E).trace) by
          linear_combination h0]
        refine neg_mem (add_mem ?_ (trace_mem_of_ideal_lem (aux_lem_13564 h_step_15392)))
        rw [show m + 1 + 1 = 1 + (m + 1) by omega, pow_add, pow_one]
        exact trace_mem_of_ideal_lem (aux_lem_13564 (aux_lem_27565 aux_sym_1538 hY))
      rw [show w i = w i * aux_sym_6671.aux_sym_9261 H.L O i (op i) * Ring.inverse (aux_sym_6671.aux_sym_9261 H.L O i (op i)) by
        rw [mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi), mul_one]]
      exact Ideal.mul_mem_right _ _ hx
    · obtain ⟨mm, ν, cr⟩ := γ.aux_sym_8325.aux_sym_3150 hi (aux_sym_9255 i)
      obtain ⟨a, ha⟩ := mid cr
      have hwa : H.wt a = H.wt i + H.wt (op i) := H.aux_sym_8744 i (op i) a ha
      have h_step_45126 : Y ∈ AuxStruct242 H O Λ := sub_mem (aux_mem_lem_1235 h_step_41074) (by rw [← diagonal_one]; exact aux_mem_lem_1043 (zero_mem Λ) _)
      have h_step_46113 : Y a (op i) = 0 := h_step_45126 a (op i) (by rw [hwa, add_sub_cancel_right]; exact hΛ)
      have h_step_26854 : ad H.L O w a (op i) = w i * (H.L.c i a (op i) : O) := by
        rw [sum_eq_lem_584, Finset.sum_eq_single i]
        · intro k _ hk
          have : H.L.c k a (op i) = 0 := by
            by_contra hc
            have e := H.aux_sym_8744 k (op i) a hc
            rw [hwa] at e
            exact hk (H.one k i (add_right_cancel e).symm (by rw [(add_right_cancel e).symm]; exact hi))
          rw [this, Int.cast_zero, mul_zero]
        · simp
      have hx := h_step_15392 a (op i)
      rw [Matrix.sub_apply, h_step_46113, h_step_26854, zero_sub] at hx
      have hu := γ.str i a (op i) ha
      rw [show w i = -(-(w i * (H.L.c i a (op i) : O))) * Ring.inverse ((H.L.c i a (op i) : ℤ) : O) by
        rw [neg_neg, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]]
      exact Ideal.mul_mem_right _ _ (neg_mem hx)
  obtain ⟨aux_sym_3795, h_step_16013⟩ := aux_eq_zero_lem_2122 γ.aux_sym_8325
  set aux_sym_1808 : aux_sym_3583 n O := fun j => if H.wt j = 0 then w j else 0 with h_step_16362
  have h_step_34440 : idealDef_30 J aux_sym_1808 := fun j => by
    simp only [h_step_16362]; split_ifs
    · exact hw j
    · exact J.zero_mem
  have h_step_55062 : idealDef_30 (I ^ (m + 1 + 1)) (w - aux_sym_1808) := fun j => by
    simp only [h_step_16362, Pi.sub_apply]; split_ifs with hj
    · rw [sub_self]; exact zero_mem _
    · rw [sub_zero]; exact hwr j hj
  set τ : Fin l → O := fun k => ∑ j, aux_sym_1808 j * (aux_sym_3795 j k : O) with h_step_20118
  have hτ : ∀ k, τ k ∈ J := fun k => Ideal.sum_mem _ fun j _ => J.mul_mem_right _ (h_step_34440 j)
  have aux_sym_5150 : ad H.L O aux_sym_1808 = diagonal fun a => ∑ k, (H.wt a k : O) * τ k := by
    ext a b
    rw [sum_eq_lem_584, diagonal_apply]
    split_ifs with hab
    · subst hab
      have : ∀ j, aux_sym_1808 j * (H.L.c j a a : O) = ∑ k, (H.wt a k : O) * (aux_sym_1808 j * (aux_sym_3795 j k : O)) := fun j => by
        by_cases hj : H.wt j = 0
        · rw [h_step_16013 j hj a]; simp only [dotProduct]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        · simp [h_step_16362, hj]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
      simp only [h_step_20118, Finset.mul_sum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : H.wt j = 0
      · rw [aux_eq_zero_lem_1935 hj hab, Int.cast_zero, mul_zero]
      · simp [h_step_16362, hj]
  have h_step_4656 : I ≤ (⊥ : Ideal O).jacobson := IsAdicComplete.le_jacobson_bot I
  let v : Fin l → Oˣ := fun k => (Ideal.mem_jacobson_bot.1 (h_step_4656 (hJI (hτ k))) 1).unit
  have aux_sym_6589 : ∀ k, (v k : O) = 1 + τ k := fun k => by simp [v, add_comm]
  have aux_sym_8012 : idealDef_117 (J * J) (aux_sym_2003 H v - (1 + ad H.L O aux_sym_1808)) := by
    rw [aux_sym_5150, ← diagonal_one, diagonal_add, aux_sym_2003, diagonal_sub]
    intro a b
    rw [diagonal_apply]
    split_ifs with hab
    · exact sum_mem_of_ideal_lem hτ v aux_sym_6589 (H.wt a)
    · exact (J * J).zero_mem
  refine ⟨u₁ * v, ?_, ?_⟩
  · rw [← aux_sym_1641, show aux_sym_2003 H u₁ * aux_sym_2003 H v - aux_sym_2003 H u₀ = aux_sym_2003 H u₁ * ((aux_sym_2003 H v - (1 + ad H.L O aux_sym_1808)) + ad H.L O aux_sym_1808) + (aux_sym_2003 H u₁ - aux_sym_2003 H u₀) by
      noncomm_ring]
    exact aux_lem_18510 (aux_lem_17828 (aux_lem_18510 (aux_lem_31458 (le_trans Ideal.mul_le_right hJI) aux_sym_8012)
      (aux_lem_31458 hJI (of_ideal_lem_19 h_step_34440)))) h1
  · rw [← aux_sym_1641, hMN, h_step_21492]
    rw [show aux_sym_2003 H u₁ * (1 + Y) - aux_sym_2003 H u₁ * aux_sym_2003 H v = aux_sym_2003 H u₁ * ((Y - ad H.L O w) + ad H.L O (w - aux_sym_1808) - (aux_sym_2003 H v - (1 + ad H.L O aux_sym_1808))) by
      rw [aux_sym_6328]; noncomm_ring]
    exact aux_lem_17828 (aux_lem_26870 (aux_lem_18510 h_step_15392 (of_ideal_lem_19 h_step_55062)) (aux_lem_31458 h_step_16957 aux_sym_8012))
end h_step_45564

section h_step_47611
open aux_sym_6671.L aux_sym_6671.aux_sym_5566.MatrixDetNs54
variable {H : AuxNs4060 n l} {Λ : AuxStruct24 l} {I : Ideal O}

theorem subring_eq_lem_10 [IsAdicComplete I O] (γ : AuxNs1249 H O) {op : Fin n → Fin n} (aux_sym_9255 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (aux_sym_6671.aux_sym_9261 H.L O i (op i))) (t₀ : aux_sym_5046 n O) (ht₀ : t₀ ∈ T H (⊤ : Subring O))
    (hreg : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) (g : aux_sym_5046 n O) (h_step_47354 : g ∈ G H Λ (⊤ : Subring O))
    (hcg : idealDef_9 I g t₀) : ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), idealDef_9 I k 1 ∧ k * g = t * k := by
  classical
  obtain ⟨u₀, -, rfl⟩ := aux_sym_5469.1 ht₀
  have hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((aux_sym_78 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) := by
    intro i hi hΛ
    have h := hreg i hi hΛ
    simp only [aux_sym_2003, diagonal_apply_eq] at h
    have e : ((aux_sym_78 u₀⁻¹ (H.wt i) : Oˣ) : O) * ((aux_sym_78 u₀ (H.wt i) : Oˣ) : O) = 1 := by
      rw [← Units.val_mul, ← aux_eq_lem_4575, inv_mul_cancel]; simp [aux_sym_78]
    rw [show ((aux_sym_78 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1 = -(((aux_sym_78 u₀⁻¹ (H.wt i) : Oˣ) : O) * (((aux_sym_78 u₀ (H.wt i) : Oˣ) : O) - 1)) by
      linear_combination e]
    exact ((Units.isUnit _).mul h).neg
  have hg : idealDef_117 I (g - aux_sym_2003 H u₀) := hcg
  obtain ⟨L, hL, aux_sym_6778⟩ := trace_eq_zero_lem_8 (Λ := Λ) aux_sym_9255 hκ hχ hg
  have hsL : ∀ i ∈ finsetListDef_6 H Λ, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => (aux_sym_3932 H Λ i).1 hi
  have h_step_47730 : ∀ i ∈ (finsetListDef_6 H Λ).reverse, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => hsL i (List.mem_reverse.1 hi)
  set k := listProdDef_2 H (Ring.inverse 2) (finsetListDef_6 H Λ) L
  set k' := listProdDef_2 H (Ring.inverse 2) (finsetListDef_6 H Λ).reverse (-L)
  have h_step_3248 : k * k' = 1 := eq_of_list_lem_30 γ.toAuxStruct77 _ (fun i hi => (hsL i hi).1) L
  have h_step_9388 : k' * k = 1 := by
    have := eq_of_list_lem_30 γ.toAuxStruct77 (finsetListDef_6 H Λ).reverse (fun i hi => (h_step_47730 i hi).1) (-L)
    rwa [List.reverse_reverse, neg_neg] at this
  have hM : auxDef_7642 H Λ g L ∈ G H Λ (⊤ : Subring O) := mul_mem (mul_mem (subring_mem_of_list_lem _ hsL L) h_step_47354) (subring_mem_of_list_lem _ h_step_47730 (-L))
  have aux_sym_10209 : ∀ m : ℕ, ∃ u₁ : Fin l → Oˣ, idealDef_117 I (aux_sym_2003 H u₁ - aux_sym_2003 H u₀) ∧ idealDef_117 (I ^ (m + 1)) (auxDef_7642 H Λ g L - aux_sym_2003 H u₁) := by
    intro m
    induction m with
    | zero => exact ⟨u₀, by rw [sub_self]; exact aux_lem_10463, by rw [zero_add, pow_one]; exact aux_lem_21428 hg hL⟩
    | succ m ih =>
      obtain ⟨u₁, h1, h2⟩ := ih
      exact exists_of_trace_subring_lem γ aux_sym_9255 hκ hM aux_sym_6778 h1 h2
  have aux_sym_3024 : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hoff : ∀ a b, a ≠ b → auxDef_7642 H Λ g L a b = 0 := by
    intro a b hab
    refine IsHausdorff.haus' (I := I) _ fun m => (aux_sym_3024 _ _ _).2 ?_
    obtain ⟨u₁, -, h2⟩ := aux_sym_10209 m
    have := h2 a b
    rw [Matrix.sub_apply, aux_sym_2003, diagonal_apply_ne _ hab, sub_zero] at this
    rw [sub_zero]
    exact Ideal.pow_le_pow_right m.le_succ this
  have h_step_33150 : auxDef_7642 H Λ g L = diagonal fun a => auxDef_7642 H Λ g L a a := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [diagonal_apply_ne _ hab, hoff a b hab]
  obtain ⟨M', -, hMM'⟩ := aux_lem_3476 γ.toAuxStruct77 hM
  have h_step_45126 : auxDef_7642 H Λ g L ∈ AuxStruct242 H O {0} := by rw [h_step_33150]; exact aux_mem_lem_1043 (Set.mem_singleton 0) _
  have h_step_26114 : auxDef_7642 H Λ g L ∈ T H (⊤ : Subring O) := γ.tor (aux_lem_5962 γ.toAuxStruct77 hM) hMM' h_step_45126 fun _ => Subring.mem_top _
  refine ⟨k, subring_mem_of_list_lem _ hsL L, _, h_step_26114, fun i j => of_list_lem_56 _ hL i j, ?_⟩
  rw [auxDef_7642, mul_assoc, h_step_9388, mul_one]
end h_step_47611

open aux_sym_6671.L aux_sym_6671.aux_sym_5566.MatrixDetNs54 in
theorem aux_lem_8468 : auxDef_9754 := by
  intro n l H σ
  obtain ⟨c₀, hc₀⟩ := aux_lem_11270 σ
  choose op aux_sym_9255 h_step_53081 using σ.aux_sym_2786
  have h_step_42868 : ∀ i, aux_sym_6671.aux_sym_9261 H.L ℤ i (op i) ≠ 0 := fun i h => h_step_53081 i (by
    have : aux_sym_6671.aux_sym_9261 H.L ℝ i (op i) = ((aux_sym_6671.aux_sym_9261 H.L ℤ i (op i) : ℤ) : ℝ) := by simp [aux_sym_6671.aux_sym_9261]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, hc1⟩ := Finite.exists_le fun i : Fin n => (aux_sym_6671.aux_sym_9261 H.L ℤ i (op i)).natAbs
  refine ⟨c₀ + c1 + 2, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : AuxNs1249 H O := hc₀ _ (by omega) O hu
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (aux_sym_6671.aux_sym_9261 H.L O i (op i)) := fun i _ => by
    have : aux_sym_6671.aux_sym_9261 H.L O i (op i) = ((aux_sym_6671.aux_sym_9261 H.L ℤ i (op i) : ℤ) : O) := by simp [aux_sym_6671.aux_sym_9261]
    rw [this]
    exact aux_sym_9398 hu (h_step_42868 i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => subring_eq_lem_10 γ aux_sym_9255 hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact subring_mem_of_ideal_lem I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy

end aux_sym_6671.aux_sym_5566
