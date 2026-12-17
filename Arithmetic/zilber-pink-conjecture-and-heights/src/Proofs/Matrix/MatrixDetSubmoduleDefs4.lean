import Proofs.Matrix.MatrixSubmoduleFinsetEq7
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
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
theorem aux_eq_lem_16210 (u : Fin l → Rˣ) (i) (a : R) : aux_sym_2003 H u * x H i a = x H i (aux_sym_78 u (H.wt i) * a) * aux_sym_2003 H u := aux_eq_lem_5041 (aux_eq_lem_9142 u i) a
theorem aux_eq_lem_10068 (u : Fin l → Rˣ) (i) (a : R) : x H i a * aux_sym_2003 H u = aux_sym_2003 H u * x H i ((aux_sym_78 u (H.wt i))⁻¹.1 * a) := by
  rw [aux_eq_lem_16210, Units.mul_inv_cancel_left]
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
theorem aux_eq_lem_13333 (h : g ∈ T H A) (hu : g' ∈ U H A Ψ) : ∃ y ∈ U H A Ψ, g * g' = y * g := by
  obtain ⟨u, a, rfl⟩ := aux_sym_5469.1 h
  exact eq_of_submonoid_lem_2 _ (fun i b c d e => ⟨_, aux_mem_lem_1901 b c (mul_mem (aux_sym_4035 a _).1 e), aux_eq_lem_16210 u i d⟩) hu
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

end aux_sym_6671.aux_sym_5566.aux_sym_10
