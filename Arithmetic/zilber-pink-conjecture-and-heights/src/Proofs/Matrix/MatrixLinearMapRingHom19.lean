import Proofs.MvPolynomial.MvpolyMatrixDetDefs12
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' ρ v : Fin l → ℤ} {Λ : AuxStruct24 l}

abbrev aux_decl_845 (l : ℕ) := Module.End ℤ (Fin l → ℤ)
def aux_sym_8801 (v ν : Fin l → ℤ) : aux_decl_845 l where
  toFun w := w - (w ⬝ᵥ ν) • v
  map_add' a b := by rw [add_dotProduct, add_smul]; abel
  map_smul' c a := by rw [smul_dotProduct, RingHom.id_apply, smul_sub, smul_assoc]
theorem aux_eq_lem_4051 (v ν w : Fin l → ℤ) : aux_sym_8801 v ν w = w - (w ⬝ᵥ ν) • v := rfl
theorem aux_eq_lem_14259 (v ν w μ : Fin l → ℤ) : aux_sym_8801 v ν w ⬝ᵥ μ = w ⬝ᵥ μ - w ⬝ᵥ ν * v ⬝ᵥ μ := by rw [aux_eq_lem_4051, sub_dotProduct, smul_dotProduct, smul_eq_mul]
theorem AuxNs1361.aux_sym_74 (c : AuxNs1361 H i j m ν) (w) : aux_sym_8801 (H.wt i) ν (aux_sym_8801 (H.wt i) ν w) = w := by
  rw [aux_eq_lem_4051 _ _ (aux_sym_8801 _ _ _), aux_eq_lem_14259, c.two, aux_eq_lem_4051]; module
theorem AuxNs1361.aux_sym_487 (c : AuxNs1361 H i j m ν) : aux_sym_8801 (H.wt i) ν * aux_sym_8801 (H.wt i) ν = 1 := LinearMap.ext c.aux_sym_74
theorem AuxNs1361.aux_sym_4077 (c : AuxNs1361 H i j m ν) : aux_sym_8801 (H.wt i) ν (H.wt i) = -H.wt i := by rw [aux_eq_lem_4051, c.two]; module
theorem AuxNs1361.symm (c : AuxNs1361 H i j m ν) : AuxNs1361 H j i m (-ν) :=
  ⟨(add_comm _ _).trans c.aux_sym_2786, c.ne, by rw [dotProduct_neg, c.aux_sym_4350, neg_neg], by
    rw [← neg_sub, smul_neg, c.aux_sym_1028, ← smul_neg, diagonal_neg]; simp only [dotProduct_neg],
    fun a => by have := c.aux_sym_2926 a; rw [dotProduct_neg]; omega, fun k => by
      simp only [dotProduct_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, c.form, neg_sq, c.aux_sym_191, Pi.neg_apply]⟩
theorem AuxNs1361.aux_sym_4713 (c : AuxNs1361 H i j m ν) : aux_sym_8801 (H.wt j) (-ν) = aux_sym_8801 (H.wt i) ν := LinearMap.ext fun w => by
  rw [aux_eq_lem_4051, aux_eq_lem_4051, c.aux_sym_191, dotProduct_neg, neg_smul_neg]
theorem aux_mem_lem_909 {M : aux_sym_5046 n R} (h : M ∈ AuxStruct242 H R {v}) {b} (e : M *ᵥ Pi.single b 1 ≠ 0) : H.wt b + v ∈ Set.range H.wt := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 e
  exact ⟨a, by_contra fun f => ha (by simpa using h a b fun g => f (sub_eq_iff_eq_add'.1 g))⟩
variable (H Λ ρ) in
def AuxNs11 (v : Fin l → ℤ) : Prop := v ∈ Set.range H.wt ∧ v ∈ Λ ∧ 0 < v ⬝ᵥ ρ
variable (H Λ ρ) in
def auxDef_9905 (v : Fin l → ℤ) : Prop := AuxNs11 H ρ Λ v ∧ ∀ a b, AuxNs11 H ρ Λ a → AuxNs11 H ρ Λ b → v ≠ a + b
variable (H) in
def aux_sym_4259 (p : (Fin l → ℤ) → Prop) : Set (aux_decl_845 l) := {ω | ∃ i j m ν, AuxNs1361 H i j m ν ∧ p (H.wt i) ∧ ω = aux_sym_8801 (H.wt i) ν}
variable (H Λ) in
def aux_sym_1475 : Submonoid (aux_decl_845 l) := .closure (aux_sym_4259 H (· ∈ Λ))
theorem aux_sym_5287 (c : AuxNs1361 H i j m ν) (h : H.wt i ∈ Λ) : aux_sym_8801 (H.wt i) ν ∈ aux_sym_1475 H Λ := Submonoid.subset_closure ⟨i, j, m, ν, c, h, rfl⟩
theorem aux_le_lem_7429 : aux_sym_1475 H Λ ≤ AuxNs5709 (aux_sym_1475 H Λ) := Submonoid.closure_le.2 (by rintro _ ⟨i, j, m, ν, c, h, rfl⟩; exact ⟨_, aux_sym_5287 c h, c.aux_sym_487, c.aux_sym_487⟩)
theorem AuxNs11.aux_decl_246 (h : AuxNs11 H ρ Λ v) (h' : AuxNs11 H ρ Λ (-v)) : False := by
  have := h.2.2; have := h'.2.2; rw [neg_dotProduct] at this; omega
theorem AuxNs11.aux_sym_82 (h : AuxNs11 H ρ Λ v) : v ≠ 0 := fun e => by simpa [e] using h.2.2
theorem aux_lem_13781 {p : (Fin l → ℤ) → Prop} (h : ∀ v, AuxNs11 H ρ Λ v → (∀ w, AuxNs11 H ρ Λ w → w ⬝ᵥ ρ < v ⬝ᵥ ρ → p w) → p v)
    (aux_sym_6589 : AuxNs11 H ρ Λ v) : p v := by
  induction e : (v ⬝ᵥ ρ).toNat using Nat.strong_induction_on generalizing v with
  | _ k ih => exact h v aux_sym_6589 fun w a b => ih _ (by have := a.2.2; omega) a rfl
theorem aux_decl_194 (h : ∀ a, auxDef_9905 H ρ Λ a → a ⬝ᵥ ν ≤ 0) (aux_sym_6589 : AuxNs11 H ρ Λ v) : v ⬝ᵥ ν ≤ 0 :=
  aux_lem_13781 (p := fun v => v ⬝ᵥ ν ≤ 0) (fun v a ih => by_contra fun e => e (h v ⟨a, by
    rintro b c d f rfl
    have := d.2.2; have := f.2.2; have := ih b d; have := ih c f
    rw [add_dotProduct] at *
    omega⟩)) aux_sym_6589

variable (σ : Std H) {ω : aux_decl_845 l}
include σ
theorem Std.aux_decl_166 (c : AuxNs1361 H i j m ν) (aux_sym_6589 : v ∈ Set.range H.wt) (h : 0 < v ⬝ᵥ ν) :
    v - H.wt i ∈ Set.range H.wt ∧ aux_sym_8801 (H.wt i) ν v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := aux_sym_6589
  have m0 : (m / 2 : ℝ) ≠ 0 := by simpa using c.ne
  have s := aux_mem_lem_183 (H := H) (R := ℝ) (ν := ν) b
  have aux_sym_8407 := c.aux_sym_2134 σ.aux_lem_26825 (μ := m / 2) (by ring) s
  have aux_sym_6691 := c.aux_sym_2134 σ.aux_lem_26825 (μ := m / 2) (by ring) (aux_mem_lem_195 s c.aux_sym_4350)
  rw [c.z (aux_mem_lem_195 s c.two) (by omega), mulVec_zero, zero_add] at aux_sym_8407
  have e := aux_mem_lem_2560 (H := H) (R := ℝ) (S := {H.wt j}) rfl
  have n1 : ad H.L ℝ (Pi.single j 1) *ᵥ Pi.single b 1 ≠ 0 := fun f => by
    rw [f, mulVec_zero] at aux_sym_8407
    simpa [m0, h.ne'] using congrFun aux_sym_8407 b
  have aux_sym_6544 := aux_mem_lem_909 e n1
  rw [c.aux_sym_191, ← sub_eq_add_neg] at aux_sym_6544
  refine ⟨aux_sym_6544, ?_⟩
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.aux_sym_2926 b; omega
  · rwa [aux_eq_lem_4051, f, one_smul]
  · rw [aux_eq_lem_4051, f, two_smul, sub_eq_add_neg, neg_add, ← c.aux_sym_191]
    refine aux_mem_lem_909 (aux_mem_lem_1909 e e (by rintro _ rfl _ rfl; rfl)) fun g => ?_
    rw [aux_sym_8407, mulVec_mulVec _ (ad H.L ℝ (Pi.single j 1)) (ad H.L ℝ (Pi.single j 1)), g, f, mulVec_smul, mulVec_zero, ← add_smul,
      eq_comm, smul_eq_zero] at aux_sym_6691
    exact aux_sym_6691.elim (fun t => m0 (by push_cast at t; linarith)) n1
theorem Std.aux_mem_lem_2390 (c : AuxNs1361 H i j m ν) (aux_sym_6589 : v ∈ Set.range H.wt) : aux_sym_8801 (H.wt i) ν v ∈ Set.range H.wt := by
  rcases lt_trichotomy 0 (v ⬝ᵥ ν) with h | h | h
  exacts [(σ.aux_decl_166 c aux_sym_6589 h).2, by rwa [aux_eq_lem_4051, ← h, zero_smul, sub_zero], c.aux_sym_4713 ▸ (σ.aux_decl_166 c.symm aux_sym_6589 (by simpa using h)).2]
theorem Std.aux_mem_lem_1982 (aux_sym_6589 : v ∈ Set.range H.wt) : -v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := aux_sym_6589; exact (σ.aux_sym_2786 b).imp fun _ h => eq_neg_of_add_eq_zero_right h.1
theorem Std.aux_mem_lem_99 (h : ω ∈ aux_sym_1475 H Λ) : (∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) ∧ ∀ v, ω v - v ∈ Λ := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨fun _ a => a, fun v => by simp⟩
  | mul a b _ _ ha hb => exact ⟨fun v c => ha.1 _ (hb.1 v c), fun v => by simpa using add_mem (ha.2 (b v)) (hb.2 v)⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    exact ⟨fun _ => σ.aux_mem_lem_2390 c, fun v => by rw [aux_eq_lem_4051, sub_sub_cancel_left]; exact neg_mem (zsmul_mem h _)⟩
theorem Std.aux_mem_lem_2154 (h : ω ∈ aux_sym_1475 H Λ) (aux_sym_6589 : v ∈ Λ) : ω v ∈ Λ := by simpa using add_mem ((σ.aux_mem_lem_99 h).2 v) aux_sym_6589
theorem Std.aux_eq_lem_10627 (h : ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) (v) : ω v ⬝ᵥ ν' = v ⬝ᵥ ν := by
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_dotProduct, h _ (σ.base.1 k)]
theorem Std.conj' {ω' : aux_decl_845 l} (h : ∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) (h' : ∀ v ∈ Set.range H.wt, ω' v ∈ Set.range H.wt)
    (k : ω' * ω = 1) (c : AuxNs1361 H i j m ν) (c' : AuxNs1361 H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * aux_sym_8801 (H.wt i) ν = aux_sym_8801 (H.wt i') ν' * ω := by
  have s : ∀ d, ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' - v ⬝ᵥ ν = d → v - d • H.wt i ∈ Set.range H.wt ∧
      ω (v - d • H.wt i) ⬝ᵥ ν' - (v - d • H.wt i) ⬝ᵥ ν = d := fun d v a b => ⟨by
    have := h' _ (σ.aux_mem_lem_2390 c' (h _ (σ.aux_mem_lem_2390 c a)))
    rwa [show aux_sym_8801 (H.wt i') ν' (ω (aux_sym_8801 (H.wt i) ν v)) = ω (v - d • H.wt i) by
      simp only [aux_eq_lem_4051, map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c'.two, ← b, smul_eq_mul]
      module, ← Module.End.mul_apply, k] at this, by simp only [map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c.two, c'.two, smul_eq_mul]; omega⟩
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, aux_eq_lem_4051, aux_eq_lem_4051, map_sub, map_smul, ← e, σ.aux_eq_lem_10627 (ω := ω) (ν := ν) (ν' := ν') ?_ v]
  rintro _ ⟨b, rfl⟩
  obtain ⟨a1, a2⟩ := s _ _ ⟨b, rfl⟩ rfl
  obtain ⟨a3, aux_sym_6438⟩ := s _ _ a1 a2
  obtain ⟨⟨a, aux_sym_6135⟩, -⟩ := s _ _ a3 aux_sym_6438
  have := c.aux_sym_2926 b
  have := c.aux_sym_2926 a
  simp only [aux_sym_6135, sub_dotProduct, smul_dotProduct, c.two, smul_eq_mul] at this
  omega
theorem Std.conj (h : ω ∈ aux_sym_1475 H Λ) (c : AuxNs1361 H i j m ν) (c' : AuxNs1361 H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * aux_sym_8801 (H.wt i) ν = aux_sym_8801 (H.wt i') ν' * ω :=
  let ⟨_, a, _, b⟩ := aux_le_lem_7429 h; σ.conj' (σ.aux_mem_lem_99 h).1 (σ.aux_mem_lem_99 a).1 b c c' e
theorem Std.aux_decl_209 (aux_sym_6589 : AuxNs11 H ρ Λ v) : ∃ i j m ν, AuxNs1361 H i j m ν ∧ auxDef_9905 H ρ Λ (H.wt i) ∧ 0 < v ⬝ᵥ ν := by
  obtain ⟨b, rfl⟩ := aux_sym_6589.1
  obtain ⟨_, _, μ, d⟩ := σ.aux_lem_22895 aux_sym_6589.aux_sym_82
  by_contra! e
  refine absurd (d.two ▸ aux_decl_194 (ν := μ) ?_ aux_sym_6589) (by norm_num)
  rintro a h
  obtain ⟨i, rfl⟩ := h.1.1
  obtain ⟨j, m, ν, c⟩ := σ.aux_lem_22895 h.1.aux_sym_82
  have a1 := c.aux_sym_7140 μ
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, d.aux_sym_7140] at a1
  exact nonpos_of_mul_nonpos_right (a1 ▸ mul_nonpos_of_nonneg_of_nonpos d.aux_sym_233.le (e i j m ν c h)) c.aux_sym_233

variable (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ρ ≠ 0)
include r
theorem Std.aux_sym_9805 (aux_sym_6589 : v ∈ Set.range H.wt) (h : v ∈ Λ) (h0 : v ≠ 0) : AuxNs11 H ρ Λ v ∨ AuxNs11 H ρ Λ (-v) := by
  obtain ⟨b, rfl⟩ := aux_sym_6589
  exact (r b h0 h).lt_or_gt.symm.imp (fun a => ⟨⟨b, rfl⟩, h, a⟩) fun a => ⟨σ.aux_mem_lem_1982 ⟨b, rfl⟩, neg_mem h, by simpa using a⟩
theorem Std.aux_sym_8857 (h : ω ∈ aux_sym_1475 H Λ) (aux_sym_6589 : AuxNs11 H ρ Λ v) : AuxNs11 H ρ Λ (ω v) ∨ AuxNs11 H ρ Λ (-ω v) :=
  σ.aux_sym_9805 r ((σ.aux_mem_lem_99 h).1 v aux_sym_6589.1) (σ.aux_mem_lem_2154 h aux_sym_6589.2.1) fun e => let ⟨ω', _, _, b⟩ := aux_le_lem_7429 h
    aux_sym_6589.aux_sym_82 ((LinearMap.congr_fun b v).symm.trans (by rw [Module.End.mul_apply, e, map_zero]))
theorem Std.aux_lem_3825 (c : AuxNs1361 H i j m ν) (s : auxDef_9905 H ρ Λ (H.wt i)) (aux_sym_6589 : AuxNs11 H ρ Λ v) (e : v ≠ H.wt i) : AuxNs11 H ρ Λ (aux_sym_8801 (H.wt i) ν v) := by
  refine (σ.aux_sym_8857 r (aux_sym_5287 c s.1.2.1) aux_sym_6589).resolve_right fun h => ?_
  have d : 0 < v ⬝ᵥ ν := by
    have := h.2.2
    rw [neg_dotProduct, aux_eq_lem_14259] at this
    exact pos_of_mul_pos_left (b := H.wt i ⬝ᵥ ρ) (by have := aux_sym_6589.2.2; omega) s.1.2.2.le
  have k := (σ.aux_sym_9805 r (σ.aux_decl_166 c aux_sym_6589.1 d).1 (sub_mem aux_sym_6589.2.1 s.1.2.1) (sub_ne_zero.2 e)).resolve_right fun k => s.2 _ _ aux_sym_6589 k (by abel)
  obtain ⟨b, rfl⟩ := aux_sym_6589.1
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.aux_sym_2926 b; omega
  · exact k.aux_decl_246 (by rwa [aux_eq_lem_4051, f, one_smul] at h)
  · exact s.2 _ _ k h (by rw [aux_eq_lem_4051, f]; module)
theorem Std.aux_lem_23682 {p : (Fin l → ℤ) → Prop} (hs : ∀ v, auxDef_9905 H ρ Λ v → p v) (hr : ∀ i j m ν, AuxNs1361 H i j m ν → auxDef_9905 H ρ Λ (H.wt i) →
    ∀ v, AuxNs11 H ρ Λ v → p v → p (aux_sym_8801 (H.wt i) ν v)) (aux_sym_6589 : AuxNs11 H ρ Λ v) : p v := aux_lem_13781 (fun v a ih => by
  obtain ⟨i, j, m, ν, c, s, d⟩ := σ.aux_decl_209 a
  by_cases e : v = H.wt i
  · exact hs v (e ▸ s)
  · have := σ.aux_lem_3825 r c s a e
    exact c.aux_sym_74 v ▸ hr i j m ν c s _ this (ih _ this (by rw [aux_eq_lem_14259]; exact sub_lt_self _ (mul_pos d s.1.2.2)))) aux_sym_6589
theorem Std.aux_eq_lem_15616 : aux_sym_1475 H Λ = .closure (aux_sym_4259 H (auxDef_9905 H ρ Λ)) := by
  refine le_antisymm (Submonoid.closure_le.2 ?_) (Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, s.1.2.1, e⟩)
  have k := fun v => σ.aux_lem_23682 r (v := v) (p := fun v => ∀ i j m ν, AuxNs1361 H i j m ν → H.wt i = v → aux_sym_8801 (H.wt i) ν ∈
      Submonoid.closure (aux_sym_4259 H (auxDef_9905 H ρ Λ))) (fun v s i j m ν c e => Submonoid.subset_closure ⟨i, j, m, ν, c, e ▸ s, rfl⟩) (by
    intro i j m ν c s v a ih i' j' m' ν' c' e
    obtain ⟨b, rfl⟩ := a.1
    obtain ⟨_, _, _, d⟩ := σ.aux_lem_22895 a.aux_sym_82
    have t : _ ∈ Submonoid.closure (aux_sym_4259 H (auxDef_9905 H ρ Λ)) := Submonoid.subset_closure ⟨i, j, m, ν, c, s, rfl⟩
    have := mul_mem (mul_mem t (ih _ _ _ _ d rfl)) t
    rwa [σ.conj (aux_sym_5287 c s.1.2.1) d c' e, mul_assoc, c.aux_sym_487, mul_one] at this)
  rintro _ ⟨i, j, m, ν, c, h, rfl⟩
  exact (σ.aux_sym_9805 r ⟨i, rfl⟩ h c.aux_sym_231).elim (fun a => k _ a _ _ _ _ c rfl) fun a => c.aux_sym_4713 ▸ k _ a _ _ _ _ c.symm c.aux_sym_191
theorem Std.aux_sym_6499 {L : List (aux_decl_845 l)} (h : ∀ s ∈ L, s ∈ aux_sym_4259 H (auxDef_9905 H ρ Λ)) : L.prod ∈ aux_sym_1475 H Λ :=
  σ.aux_eq_lem_15616 r ▸ list_prod_mem fun s a => Submonoid.subset_closure (h s a)
theorem Std.aux_sym_8974 (c : AuxNs1361 H i j m ν) (s : auxDef_9905 H ρ Λ (H.wt i)) (L : List (aux_decl_845 l)) (h : ∀ s ∈ L, s ∈ aux_sym_4259 H (auxDef_9905 H ρ Λ))
    (e : AuxNs11 H ρ Λ (-L.prod (H.wt i))) :
    ∃ L' : List (aux_decl_845 l), (∀ s ∈ L', s ∈ aux_sym_4259 H (auxDef_9905 H ρ Λ)) ∧ L'.length < L.length ∧ L'.prod = L.prod * aux_sym_8801 (H.wt i) ν := by
  induction L with
  | nil => exact (s.1.aux_decl_246 e).elim
  | cons t L ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rcases σ.aux_sym_8857 r (σ.aux_sym_6499 r h2) s.1 with a | a
    · obtain ⟨i', j', m', ν', c', s', rfl⟩ := h1
      exact ⟨L, h2, by simp, by rw [List.prod_cons, mul_assoc, σ.conj (σ.aux_sym_6499 r h2) c c'
        (by_contra fun f => (σ.aux_lem_3825 r c' s' a (Ne.symm f)).aux_decl_246 e), ← mul_assoc, c'.aux_sym_487, one_mul]⟩
    · obtain ⟨L', a1, a2, a3⟩ := ih h2 a
      exact ⟨t :: L', List.forall_mem_cons.2 ⟨h1, a1⟩, by simpa, by simp [a3, mul_assoc]⟩
theorem Std.aux_lem_33413 {p : aux_decl_845 l → Prop} (h1 : p 1) (hs : ∀ ω ∈ aux_sym_1475 H Λ, ∀ i j m ν, AuxNs1361 H i j m ν → auxDef_9905 H ρ Λ (H.wt i) →
    AuxNs11 H ρ Λ (ω (H.wt i)) → p ω → p (ω * aux_sym_8801 (H.wt i) ν)) (h : ω ∈ aux_sym_1475 H Λ) : p ω := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure ((σ.aux_eq_lem_15616 r).le h)
  clear h
  induction e : L.length using Nat.strong_induction_on generalizing L with
  | _ k ih =>
    obtain rfl | ⟨L, t, rfl⟩ := L.eq_nil_or_concat'
    · exact h1
    obtain ⟨i, j, m, ν, c, s, rfl⟩ := a t (by simp)
    have b := fun s h => a s (List.mem_append_left _ h)
    rw [List.prod_append, List.prod_singleton]
    rw [List.length_append, List.length_singleton] at e
    rcases σ.aux_sym_8857 r (σ.aux_sym_6499 r b) s.1 with d | d
    · exact hs _ (σ.aux_sym_6499 r b) i j m ν c s d (ih _ (by omega) L b rfl)
    · obtain ⟨L', a1, a2, a3⟩ := σ.aux_sym_8974 r c s L b d
      exact a3 ▸ ih _ (by omega) L' a1 rfl
theorem Std.aux_le_lem_4798 (d : ∀ v, AuxNs11 H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (h : ω ∈ aux_sym_1475 H Λ) :
    (∀ v, AuxNs11 H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ aux_sym_1475 H (aux_sym_1389 Λ ν) :=
  σ.aux_lem_33413 r (p := fun ω => (∀ v, AuxNs11 H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ aux_sym_1475 H (aux_sym_1389 Λ ν))
    (fun _ => one_mem _) (fun ω a i j m μ c s b ih k => by
      obtain ⟨i', e⟩ := b.1
      obtain ⟨_, _, _, c'⟩ := σ.aux_lem_22895 (i := i') (e ▸ b.aux_sym_82)
      have z : H.wt i' ⬝ᵥ ν = 0 := by
        have := d _ b; have := k _ s.1
        rw [Module.End.mul_apply, c.aux_sym_4077, map_neg, neg_dotProduct] at this
        rw [e]; omega
      rw [σ.conj a c c' e] at k ⊢
      exact mul_mem (aux_sym_5287 c' ⟨e ▸ b.2.1, z⟩) (ih fun v f => by simpa [aux_eq_lem_14259, z] using k v f)) h
theorem Std.aux_eq_lem_7244 (d : ∀ v, AuxNs11 H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (d' : ∀ v, AuxNs11 H ρ Λ v → 0 ≤ v ⬝ᵥ ν') (h : ω ∈ aux_sym_1475 H Λ) :
    (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν :=
  σ.aux_lem_33413 r (p := fun ω => (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν) (fun k => funext fun s => by simpa using k (Pi.single s 1))
    (fun ω a i j m μ c s b ih k => ih fun v => by
      have h1 := d' _ b; have h2 := d _ s.1; have h3 := k (H.wt i); have h4 := k (aux_sym_8801 (H.wt i) μ v)
      rw [Module.End.mul_apply, c.aux_sym_4077, map_neg, neg_dotProduct] at h3
      rw [Module.End.mul_apply, c.aux_sym_74, aux_eq_lem_14259, show H.wt i ⬝ᵥ ν = 0 by omega] at h4
      omega) h
theorem Std.aux_eq_lem_7919 (h : ω ∈ aux_sym_1475 H Λ) : (∀ v, AuxNs11 H ρ Λ v → AuxNs11 H ρ Λ (ω v)) → ω = 1 :=
  σ.aux_lem_33413 r (p := fun ω => (∀ v, AuxNs11 H ρ Λ v → AuxNs11 H ρ Λ (ω v)) → ω = 1) (fun _ => rfl)
    (fun ω _ i j m μ c s b _ k => (b.aux_decl_246 (by simpa [c.aux_sym_4077] using k _ s.1)).elim) h

end aux_sym_6671.aux_sym_5566
