import Proofs.Matrix.MatrixDetLocalRing2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R] {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : aux_sym_5046 n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ}
variable (O ϖ) in
structure aux_sym_10328 : Prop where
  mem : ϖ.1 ∈ O.toSubring
  pow : ∀ r : ℤ, (ϖ ^ r).1 ∈ O.toSubring ↔ 0 ≤ r
  fac : ∀ a : Kˣ, ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε
theorem aux_sym_1959 (d : idealDef O ϖ) : aux_sym_10328 O ϖ := by
  obtain ⟨aux_sym_10648, h, e⟩ := d
  have nu : ¬IsUnit (⟨ϖ.1, h⟩ : O) := (mem_maximalIdeal _).1 (e ▸ Ideal.mem_span_singleton_self _)
  have f : ∀ a : Kˣ, a.1 ∈ O → ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε := fun a ha => by
    obtain ⟨r, b, aux_sym_8407, aux_sym_6691⟩ := WfDvdMonoid.max_power_factor' (a₀ := (⟨a.1, ha⟩ : O)) (fun z => a.ne_zero (congrArg Subtype.val z)) nu
    obtain ⟨ε, rfl⟩ := notMem_maximalIdeal.1 (show b ∉ maximalIdeal O by rw [e, Ideal.mem_span_singleton]; exact aux_sym_8407)
    exact ⟨r, Units.map O.subtype.toMonoidHom ε, ⟨ε.1.2, ε⁻¹.1.2⟩, Units.ext (by simpa using congrArg Subtype.val aux_sym_6691)⟩
  refine ⟨h, fun r => aux_iff_lem_1909 (A := O.toSubring) h fun z => nu (IsUnit.of_mul_eq_one ⟨_, z⟩ (Subtype.ext ϖ.mul_inv)),
    fun a => (O.mem_or_inv_mem a.1).elim (f a) fun ha => ?_⟩
  obtain ⟨r, ε, p, q⟩ := f a⁻¹ (by rwa [Units.val_inv_eq_inv_val])
  exact ⟨-r, ε⁻¹, inv_mem p, by rw [_root_.zpow_neg, ← mul_inv, ← q, inv_inv]⟩
theorem aux_sym_10328.bound (φ : aux_sym_10328 O ϖ) (g : aux_sym_5046 n K) : ∃ B : ℤ, ∀ a b, ((ϖ ^ B).1 • g) a b ∈ O.toSubring := by
  have : ∀ z : K, ∃ r : ℤ, ∀ B, r ≤ B → (ϖ ^ B).1 * z ∈ O.toSubring := fun z => by
    by_cases h : z = 0
    · exact ⟨0, fun _ _ => by rw [h, mul_zero]; exact zero_mem _⟩
    obtain ⟨z, rfl⟩ := isUnit_iff_ne_zero.2 h
    obtain ⟨r, ε, p, rfl⟩ := φ.fac z
    exact ⟨-r, fun B q => by
      rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 (by omega)) p.1⟩
  choose r hr using this
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => r (g p.1 p.2)
  exact ⟨B, fun a b => hr _ B (hB (a, b))⟩
theorem aux_sym_198 (c : AuxNs1361 H i j m ν) (s : Fin l → ℤ) : 2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ s = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i ⬝ᵥ s := by
  simp only [dotProduct.eq_1 _ s, Finset.mul_sum _ _ (_ ⬝ᵥ ν), ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, ← mul_assoc, c.form, mul_assoc]
theorem aux_lt_lem_39 (c : AuxNs1361 H i j m ν) : 0 < ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 := by
  have := Finset.single_le_sum (fun a _ => sq_nonneg (H.wt a ⬝ᵥ ν)) (Finset.mem_univ i)
  rw [c.two] at this; omega
theorem box (σ : Std H) {B : ℤ} (h : ∀ a, 0 ≤ B + H.wt a ⬝ᵥ ν) : ν ∈ Set.Icc (fun _ => -B) fun _ => B := by
  have : ∀ k, -B ≤ ν k ∧ ν k ≤ B := fun k => by
    obtain ⟨i, hi⟩ := σ.base.1 k
    obtain ⟨j, e⟩ := aux_sym_2786 σ i
    have p := h i
    have q := h j
    rw [aux_eq_lem_16109 e] at q
    rw [hi, single_dotProduct] at p q
    omega
  exact ⟨fun k => (this k).1, fun k => (this k).2⟩
theorem aux_eq_lem_11085 (γ : AuxStruct77 H R) (h : g ∈ aux_sym_10408 H Λ ⊤ ν) (h' : g ∈ aux_sym_10408 H Λ ⊤ (-ν)) : g = 1 :=
  sub_eq_zero.1 (aux_sym_9410 ((aux_sym_4018 γ).1 h).2 ((aux_sym_4018 γ).1 h').2 fun v a b => by
    have p := a.2; have q := b.2; rw [dotProduct_neg] at q; omega)
theorem aux_mem_lem_2296 (γ : AuxStruct77 H R) {u} (h : g ∈ G H (aux_sym_1389 Λ ν) ⊤) (h' : g' ∈ G H (aux_sym_1389 Λ ν) ⊤) (e : g * g' = 1) (hu : u ∈ aux_sym_10408 H Λ ⊤ ν) :
    g * u * g' ∈ aux_sym_10408 H Λ ⊤ ν := by
  obtain ⟨p, q⟩ := (aux_sym_4018 γ).1 hu
  refine (aux_sym_4018 γ).2 ⟨((aux_lem_5962 γ h).mul p).mul (aux_lem_5962 γ h'), ?_⟩
  rw [show g * u * g' - 1 = g * (u - 1) * g' by rw [mul_sub, sub_mul, mul_one, e]]
  exact aux_mem_lem_1909 (S := aux_sym_326 Λ ν 0) (aux_mem_lem_1909 (aux_mem_lem_1235 h) q fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (aux_iff_lem_1787.1 a).2, zero_add]; exact b.2⟩) (aux_mem_lem_1235 h') fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (aux_iff_lem_1787.1 b).2, add_zero]; exact a.2⟩
theorem aux_sym_2601 (σ : Std H) (h : 0 < H.wt i ⬝ᵥ 1) : 0 ≤ H.wt i := (σ.base.2 i).resolve_right fun f =>
  h.not_ge (Finset.sum_nonpos fun k _ => by simpa using f k)
variable (H Λ) in
def AuxNs188 (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν
theorem AuxNs188.aux_sym_191 (d : AuxNs188 H Λ ν) (σ : Std H) (i) (_ : H.wt i ≠ 0) (h : H.wt i ∈ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ (-1)}) : H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0 := by
  obtain ⟨j, e⟩ := aux_sym_2786 σ i
  have := d j (aux_mem_lem_1490 e h.1) (aux_sym_2601 σ (by rw [aux_eq_lem_16109 e, ← dotProduct_neg]; exact h.2))
  rw [aux_eq_lem_16109 e] at this
  exact ⟨h.1, by omega⟩
section
variable (γ' : AuxNs1249 H O.toSubring) (φ : aux_sym_10328 O ϖ) {g : aux_sym_5046 n K}
include γ' φ
theorem AuxNs1249.eq_of_local_ring_lem_8 [IsLocalRing O.toSubring] (aux_sym_7269 : subringDef_10 H O.toSubring Λ) (d : AuxNs188 H Λ ν) (d' : AuxNs188 H Λ μ) (hg : g ∈ G H Λ O.toSubring)
    (h : aux_sym_491 H Λ O.toSubring (H.aux_sym_9569 ν ϖ) (g * H.aux_sym_9569 μ ϖ)) : μ = ν := by
  have γ := (γ'.map O.toSubring.subtype).toAuxStruct77
  have σ := γ'.aux_sym_8325
  obtain ⟨u, a1, s, a2, v, a3, t, aux_sym_6438, v', aux_sym_6135, rfl⟩ := γ'.aux_eq_lem_307 aux_sym_7269 (aux_sym_6287 σ).aux_sym_191 (aux_sym_6287 σ).aux_sym_191 hg
  obtain ⟨u0, aux_sym_8407, aux_sym_6691⟩ := aux_lem_11867 γ a1
  obtain ⟨s0, ⟨c1, w, c2, ω, aux_sym_10146, aux_sym_10046⟩, aux_sym_4544⟩ := aux_sym_3053.aux_decl_130 γ a2
  obtain ⟨ρ, hρ⟩ := aux_decl_343 w ν
  have h1 : aux_sym_491 H Λ O.toSubring (u * s * (v * t * v') * H.aux_sym_9569 μ ϖ) (u * (s * (v * H.aux_sym_9569 μ ϖ))) := by
    simpa only [mul_assoc] using (((aux_decl_979 φ.mem aux_sym_6135 (d'.aux_sym_191 σ)).mul t).trans (aux_lem_15306 aux_sym_6438)).mul (u * s * v)
  have h2 := (((aux_decl_979 φ.mem aux_sym_8407 (d.aux_sym_191 σ)).symm γ).trans ((h.trans h1).mul u0)).mul s0
  rw [← mul_assoc u0, mul_eq_one_comm.1 aux_sym_6691, one_mul, ← mul_assoc s0, mul_eq_one_comm.1 aux_sym_4544, one_mul, c2.aux_sym_9569 hρ] at h2
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := ((h2.symm γ).trans ⟨s0, c1, rfl⟩).mul (H.aux_sym_9569 (-ρ) ϖ)
  rw [mul_eq_one_comm.1 (aux_eq_lem_1721 ρ ϖ), one_mul] at aux_sym_5555
  have := box σ (ν := μ - ρ) (B := 0) fun a => (φ.pow _).1 (by
    have := aux_mem_lem_2079 γ'.two aux_sym_5336 a a
    rw [← aux_sym_5555, AuxNs4060.aux_sym_9569, AuxNs4060.aux_sym_9569, diagonal_mul, mul_diagonal, aux_eq_lem_5813 γ (aux_mem_lem_297 a3), one_mul, ← Units.val_mul, ← _root_.zpow_add] at this
    rwa [zero_add, sub_eq_neg_add, dotProduct_add])
  obtain rfl : μ = ρ := sub_eq_zero.1 (le_antisymm this.2 this.1)
  have p : ∀ {ν}, AuxNs188 H Λ ν → ∀ v, AuxNs11 H 1 Λ v → 0 ≤ v ⬝ᵥ ν := fun d => by rintro _ ⟨⟨i, rfl⟩, a, b⟩; exact d i a (aux_sym_2601 σ b)
  exact σ.aux_eq_lem_7244 (aux_sym_6287 σ) (p d) (p d') aux_sym_10146 fun v => aux_sym_10046 v ▸ hρ v
theorem AuxNs1249.aux_lem_23323 (hg : g ∈ G H Λ ⊤) : ∃ ν, AuxNs188 H Λ ν ∧ ∃ k ∈ G H Λ O.toSubring, aux_sym_491 H Λ O.toSubring (H.aux_sym_9569 ν ϖ) (k * g) := by
  have γ := (γ'.map O.toSubring.subtype).toAuxStruct77
  have σ := γ'.aux_sym_8325
  let D : aux_sym_5046 n K → Prop := fun y => ∃ k ∈ G H Λ O.toSubring, aux_sym_491 H Λ O.toSubring y (k * g)
  have aux_sym_4818 : ∀ {k y}, k ∈ G H Λ O.toSubring → D y → D (k * y) := fun a ⟨k, b, c⟩ => ⟨_, mul_mem a b, mul_assoc _ k g ▸ c.mul _⟩
  have aux_sym_10287 : ∀ {y y'}, aux_sym_491 H Λ O.toSubring y y' → D y → D y' := fun a ⟨k, b, c⟩ => ⟨k, b, (a.symm γ).trans c⟩
  let S : Set (Fin l → ℤ) := {ν | ∃ μ, aux_sym_7723 H Λ μ ∧ ∃ u ∈ aux_sym_10408 H Λ (⊤ : Subring K) μ, D (u * H.aux_sym_9569 ν ϖ)}
  have fin : S.Finite := by
    obtain ⟨B, hB⟩ := φ.bound g
    refine (Set.finite_Icc _ _).subset fun ν ⟨μ, _, u, p, k, q, k', q', e⟩ => box σ (B := B) fun a => (φ.pow _).1 ?_
    have := aux_lem_5108 (aux_lem_5108 (aux_mem_lem_2079 γ'.two q) hB) (aux_mem_lem_2079 γ'.two q') a a
    rwa [mul_smul_comm, smul_mul_assoc, ← e, Matrix.smul_apply, AuxNs4060.aux_sym_9569, mul_diagonal, aux_eq_lem_5813 γ p, one_mul, smul_eq_mul, ← Units.val_mul,
      ← _root_.zpow_add] at this
  have aux_sym_6746 : ∀ (ρ) {ε : Kˣ}, ε ∈ O.toSubring.toSubmonoid.units → H.aux_sym_9569 ρ ε ∈ G H Λ O.toSubring := fun ρ ε p =>
    aux_lem_7219 (aux_sym_5469.2 ⟨_, fun k => zpow_mem p _, aux_eq_lem_8453 ρ ε⟩)
  have ne : S.Nonempty := by
    obtain ⟨u, p, t, q, k, r, e⟩ := γ'.aux_sym_5282 (aux_sym_6287 σ) hg
    obtain ⟨v, -, rfl⟩ := aux_sym_5469.1 q
    choose ν ε a b using fun s => φ.fac (v s)
    refine ⟨ν, 1, aux_sym_6287 σ, u, p, aux_sym_10287 ⟨_, mul_mem (aux_lem_7219 (aux_sym_5469.2 ⟨ε, a, rfl⟩)) r, ?_⟩ ⟨1, one_mem _, .aux_lem_439 (one_mul g).symm⟩⟩
    rw [e, aux_eq_lem_8453, ← mul_assoc, mul_assoc u, mul_assoc u, aux_sym_1641, ← mul_assoc, show v = (fun s => ϖ ^ ν s) * ε from funext b]
  obtain ⟨ν, ⟨μ, aux_sym_6612, u, p, q⟩, aux_sym_4537⟩ := Set.exists_max_image S (fun ν => ∑ a, (H.wt a ⬝ᵥ ν) ^ 2) fin ne
  have h0 : D (H.aux_sym_9569 ν ϖ) := by
    refine aux_lem_21275 σ aux_sym_6612.aux_sym_191 (P := fun ρ => ∀ u ∈ aux_sym_10408 H Λ (⊤ : Subring K) ρ, u ∈ aux_sym_10408 H Λ ⊤ μ → D (u * H.aux_sym_9569 ν ϖ) → D (H.aux_sym_9569 ν ϖ))
      (fun i ρ ρ₀ ρ' r r' f d ih u p1 p2 q => ?_) (fun ρ h u p1 p2 q => ?_) aux_sym_6612 u p p q
    swap
    · rwa [aux_eq_lem_11085 γ p2 (aux_mem_lem_1318 p1 fun i _ b => ⟨b.1, h i b.1 b.2⟩), one_mul] at q
    obtain ⟨j, e⟩ := aux_sym_2786 σ i
    have hi := aux_sym_3209 d.pos.ne'
    obtain ⟨v, aux_sym_6589, a, rfl⟩ := split γ d.mem d.pos p1
    have v0 : v ∈ aux_sym_10408 H Λ ⊤ ρ₀ := aux_mem_lem_1318 aux_sym_6589 fun a _ c => ⟨c.1, (d.aux_sym_395 a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).1⟩
    have up : ∀ {v : aux_sym_5046 n K}, v ∈ aux_sym_10408 H Λ ⊤ ρ₀ → v ∈ aux_sym_10408 H Λ ⊤ ρ' := fun h => aux_mem_lem_1318 h fun a _ c =>
      let ⟨s, t⟩ := d.aux_lem_95 σ r c.1 c.2; ⟨c.1, (d.aux_sym_395 a s c.1 t).2⟩
    have aux_sym_8863 : x H i (-a) ∈ aux_sym_10408 H Λ ⊤ μ := aux_mem_lem_2095 d.mem (by rw [dotProduct_neg] at f; omega) trivial
    by_cases ha : a ∈ O.toSubring
    · have z : ∀ b : K, x H i b ∈ G H (aux_sym_1389 Λ ρ₀) ⊤ := fun b => aux_mem_lem_2281 hi ⟨d.mem, d.zero⟩ trivial
      refine ih _ (up (aux_mem_lem_2296 γ (z _) (z _) (mul_eq_one_comm.1 (aux_eq_lem_8999 γ hi a)) v0)) (by rw [mul_assoc]; exact mul_mem aux_sym_8863 p2) ?_
      simpa only [mul_assoc] using aux_sym_4818 (aux_mem_lem_2281 hi d.mem (neg_mem ha)) q
    obtain ⟨a', e1⟩ : ∃ a', a = (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a' := ⟨_, (Units.mul_inv_cancel_left _ _).symm⟩
    rw [mul_assoc, e1, ← aux_eq_lem_6558, ← mul_assoc] at q
    by_cases ha' : a' ∈ O.toSubring
    · exact ih v (up v0) (by simpa only [mul_assoc, aux_eq_lem_8999 γ hi, mul_one] using mul_mem p2 aux_sym_8863) (aux_sym_10287 ⟨_, aux_mem_lem_2281 hi d.mem ha', rfl⟩ q)
    exfalso
    obtain ⟨a', rfl⟩ : IsUnit a' := isUnit_iff_ne_zero.2 fun z => ha' (z ▸ zero_mem _)
    obtain ⟨m, τ, b, c, k, aux_sym_5336, aux_sym_5555⟩ := γ'.aux_sym_159 hi d.mem e a' ha'
    obtain ⟨s, ε, aux_sym_838, rfl⟩ := φ.fac a'
    have s1 : ¬0 ≤ s := fun z => ha' (mul_mem ((φ.pow _).2 z) aux_sym_838.1)
    have s2 : ¬0 ≤ H.wt i ⬝ᵥ ν + s := fun z => ha (by
      rw [e1, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 z) aux_sym_838.1)
    have := aux_sym_4537 (ν + s • τ) ⟨ρ', r', _, mul_mem (up v0) (aux_mem_lem_2095 (a := (ϖ ^ (H.wt j ⬝ᵥ ν)).1 * b) (aux_mem_lem_1490 e d.mem)
      (by have := d.neg; rw [aux_eq_lem_16109 e]; omega) trivial), aux_sym_10287 ⟨_, mul_mem (aux_sym_6746 τ aux_sym_838) aux_sym_5336, by
        rw [aux_sym_5555, ← aux_sym_611, ← aux_lem_19528, aux_eq_lem_11501, mul_assoc v (x H j _), ← mul_assoc (x H j _) (H.aux_sym_9569 ν ϖ), ← aux_eq_lem_6558]
        simp only [mul_assoc]⟩ q⟩
    have f1 := aux_sym_198 c ν
    have f2 := mul_pos (aux_lt_lem_39 c) (mul_pos_of_neg_of_neg (not_le.1 s1) (not_le.1 s2))
    have aux_sym_2616 : ∑ a, (H.wt a ⬝ᵥ (ν + s • τ)) ^ 2 = ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 + s * (2 * ∑ a, H.wt a ⬝ᵥ τ * H.wt a ⬝ᵥ ν) + s ^ 2 * ∑ a, (H.wt a ⬝ᵥ τ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    simp only [aux_sym_2616, f1] at this
    nlinarith
  obtain ⟨ρ, h1, aux_sym_4537⟩ := Set.exists_max_image {ν | D (H.aux_sym_9569 ν ϖ)} (fun ν => ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ 1)
    (fin.subset fun ν h => ⟨1, aux_sym_6287 σ, 1, one_mem _, by rwa [one_mul]⟩) ⟨ν, h0⟩
  refine ⟨ρ, fun i a b => by_contra fun f => ?_, h1⟩
  have hi : H.wt i ≠ 0 := aux_sym_3209 (ν := ρ) (by omega)
  obtain ⟨j, e⟩ := aux_sym_2786 σ i
  obtain ⟨m, τ, c, hm⟩ := γ'.aux_sym_3150 i j hi e
  obtain ⟨s, s1, s2⟩ := γ'.aux_mem_lem_1192 c hm
  have aux_sym_7098 := mul_mem (mul_mem (aux_mem_lem_2281 hi a (one_mem _)) (aux_mem_lem_2281 (aux_ne_zero_lem_1050 e hi) (aux_mem_lem_1490 e a) s1)) (aux_mem_lem_2281 hi a (one_mem _))
  have := aux_sym_4537 (ρ - (H.wt i ⬝ᵥ ρ) • τ) (aux_sym_10287 ⟨_, aux_sym_7098, s2.aux_sym_9569 (fun v => by
    simp only [aux_eq_lem_16384, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, c.two, smul_eq_mul]; ring) ϖ⟩ (aux_sym_4818 aux_sym_7098 h1))
  have f1 := aux_sym_198 c 1
  have f2 := mul_pos (mul_pos (aux_lt_lem_39 c) (aux_lt_lem_574 b hi)) (neg_pos.2 (not_le.1 f))
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at this
  rw [← f1] at f2
  nlinarith
end

theorem aux_lem_3336 (aux_sym_7269 : auxDef_10264) : auxDef_11512 := fun n l H σ => by
  obtain ⟨c, hc⟩ := aux_le_lem_10185 aux_sym_7269 σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.aux_sym_303
  have γ := (γ'.map O.toSubring.subtype).toAuxStruct77
  obtain ⟨ν, p, k, q, r⟩ := γ'.aux_lem_23323 (aux_sym_1959 d) hg
  obtain ⟨k', q', e⟩ := aux_lem_3476 γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', aux_sym_5336, aux_sym_1323, r1⟩ => γ'.eq_of_local_ring_lem_8 (aux_sym_1959 d) (b Λ) p p' (mul_mem q aux_sym_1323) (r.trans (mul_assoc k aux_sym_5336 _ ▸ aux_sym_491.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this

end aux_sym_6671.aux_sym_5566.aux_sym_10
