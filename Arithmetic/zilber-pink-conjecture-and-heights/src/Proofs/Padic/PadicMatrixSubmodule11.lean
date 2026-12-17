import Proofs.Matrix.MatrixTraceSubmodule30
import Proofs.Matrix.MatrixFinrankSubmodule41
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_6424
open Matrix Set aux_sym_6671.aux_sym_5566.aux_sym_5531
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : aux_sym_1473 n K} {g g' ω ω' ε : aux_sym_5046 n K} {h s : aux_sym_3583 n K} {c d : Fin n → ℤ}
variable (A ε) in
def aux_sym_3340 : Set (aux_sym_5046 n K) := {x | x ∈ aux_sym_2916 A ∧ (1 - ε) * x = 1 - ε}
variable (K d) in
abbrev aux_sym_3956 : aux_sym_5046 n K := aux_sym_294 K fun a => d a ≠ 0
theorem aux_lem_10219 (t : K) (g : aux_sym_5046 n K) : aux_decl_266 (aux_sym_3956 K d) (t • g) = t ^ (Finset.univ.filter fun a => d a ≠ 0).card * aux_decl_266 (aux_sym_3956 K d) g := by
  rw [← one_mul g, ← smul_mul_assoc, aux_eq_lem_12450 aux_eq_lem_7100 (Or.inl (by rw [mul_smul_comm, mul_one, smul_mul_assoc, aux_eq_lem_7100])), one_mul, aux_decl_266,
    mul_smul_comm, mul_one, smul_mul_assoc, aux_eq_lem_7100, show t • aux_sym_3956 K d + (1 - aux_sym_3956 K d) = diagonal fun a => if d a ≠ 0 then t else 1 by
      ext a b; by_cases e : a = b <;> by_cases f : d b = 0 <;> simp [aux_sym_294, e, f], det_diagonal, Finset.prod_ite]
  simp
variable (A) in
def aux_sym_2464 {t : K} (t0 : t ≠ 0) : AddSubgroup (Fin n → ℤ) where
  carrier := {c | aux_sym_358 t c ∈ aux_sym_2916 A}
  zero_mem' := show aux_sym_358 t 0 ∈ aux_sym_2916 A from aux_eq_lem_6622 (n := n) t ▸ one_mem _
  add_mem' := fun {a b} p q => show aux_sym_358 t (a + b) ∈ aux_sym_2916 A from aux_lem_14930 t0 a b ▸ mul_mem p q
  neg_mem' := fun {a} p => by
    obtain ⟨g, q, r⟩ := aux_eq_lem_7765 p
    rwa [← left_inv_eq_right_inv (by rw [aux_lem_14930 t0, neg_add_cancel, aux_eq_lem_6622] : aux_sym_358 t (-a) * aux_sym_358 t a = 1) r] at q
variable (σ : aux_sym_5458 A ε h d)
include σ
theorem aux_sym_5458.eq : ε * aux_sym_3956 K d = aux_sym_3956 K d := Matrix.ext_of_mulVec_single fun b => by
  rw [← mulVec_mulVec, aux_sym_3956, aux_sym_294, aux_eq_lem_11262]
  split_ifs with f
  · rw [one_smul, σ.aux_decl_401 (aux_mem_lem_1260 b) f]
  · rw [zero_smul, mulVec_zero]
theorem aux_sym_5458.aux_sym_274 (w : ω ∈ aux_sym_2554 A) : aux_sym_3956 K d * ω = aux_sym_3956 K d * ω * aux_sym_3956 K d :=
  aux_eq_lem_15869 fun a b p q => σ.toAuxStruct291.aux_mem_lem_498 w σ.aux_sym_4684.1 a b (by rwa [not_not.1 q, sub_zero])
theorem aux_sym_5458.aux_sym_4062 (w : ω ∈ aux_sym_2554 A) : ω * aux_sym_3956 K d = aux_sym_3956 K d * ω * aux_sym_3956 K d :=
  aux_eq_lem_10299 fun a b p q => σ.toAuxStruct291.aux_mem_lem_498 w σ.aux_sym_4684.1 a b (by rwa [not_not.1 p, zero_sub, mem_singleton_iff, neg_eq_zero])
theorem aux_sym_5458.aux_decl_78 (k : g ∈ aux_sym_2916 A) (z : ∀ a b, d a = 0 → d b = 0 → (g - 1) a b = 0) : g ∈ aux_sym_3340 A ε := by
  have e1 : (1 - ε) * (1 - aux_sym_3956 K d) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.eq, one_mul, sub_self, sub_zero]
  have e2 : (1 - aux_sym_3956 K d) * (1 - ε) = 1 - ε := by rw [sub_mul, one_mul, mul_sub, σ.aux_sym_274 σ.aux_sym_5619, ← σ.aux_sym_4062 σ.aux_sym_5619, σ.eq, mul_one, sub_self, sub_zero]
  have aux_sym_7858 : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.idem, one_mul, sub_self, sub_zero]
  have aux_sym_755 : (1 - aux_sym_3956 K d) * (g - 1) * (1 - aux_sym_3956 K d) = 0 := Matrix.ext fun a b => by
    rw [aux_sym_3956, aux_sym_294, ← diagonal_one, diagonal_sub, mul_diagonal, diagonal_mul, diagonal_one]
    by_cases p : d a = 0 <;> by_cases q : d b = 0 <;> simp [p, q, z, -Matrix.sub_apply]
  refine ⟨k, sub_eq_zero.1 ?_⟩
  rw [← mul_sub_one, ← aux_sym_7858, mul_assoc, ((aux_lem_19826 k (sub_mem (one_mem _) σ.aux_sym_5619)).sub_right (.one_right _)).eq]
  calc _ = (1 - ε) * (1 - aux_sym_3956 K d) * ((g - 1) * ((1 - aux_sym_3956 K d) * (1 - ε))) := by rw [e1, e2]
    _ = (1 - ε) * ((1 - aux_sym_3956 K d) * (g - 1) * (1 - aux_sym_3956 K d)) * (1 - ε) := by simp only [mul_assoc]
    _ = 0 := by rw [aux_sym_755, mul_zero, zero_mul]
theorem aux_sym_5458.aux_sym_1553 (w : ω ∈ aux_sym_2554 A) (z : ω * aux_sym_3956 K d ≠ 0) : aux_decl_266 (aux_sym_3956 K d) ω ≠ 0 := fun e => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
  have e1 := congrArg (aux_sym_3956 K d *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, aux_eq_lem_7100, mul_one, sub_self, add_zero, mulVec_zero] at e1
  rw [add_mulVec, e1, zero_add, sub_mulVec, one_mulVec, sub_eq_zero] at e
  rw [← σ.aux_sym_4062 w, ← mulVec_mulVec, ← e] at e1
  exact z (by rw [← σ.eq, ← mul_assoc, σ.aux_sym_4696 ω w v (by rw [e, mulVec_mulVec, σ.eq]) v0 e1, zero_mul])
theorem aux_sym_5458.aux_lem_18354 (a : aux_sym_10576 A g) (f : ∀ s, aux_sym_4881 A h s → g *ᵥ s = s) (p : c ∈ aux_sym_235 A d) : g ∈ aux_sym_10453 K c {0} := by
  obtain ⟨s, k, e⟩ := σ.aux_sym_7356 p
  exact aux_mem_lem_2007 (by rw [← e, a, f s k])
theorem aux_sym_5458.aux_sym_5205 (ex : aux_sym_10278.expISupDef) (a1 : aux_sym_10576 A g) (e : g * g' = 1) (a2 : ∀ ω ∈ aux_sym_2554 A, Commute ω g) (f : ∀ s, aux_sym_4881 A h s → g *ᵥ s = s) :
    ∃ ω : Fin n → aux_sym_5046 n K, (∀ a, ω a ∈ aux_sym_2554 A ∧ aux_decl_266 (aux_sym_3956 K d) (ω a) ≠ 0 ∧ (d a = 0 → ω a = 1) ∧ g *ᵥ ε *ᵥ Pi.single a 1 = ω a *ᵥ ε *ᵥ Pi.single a 1) ∧
      ∀ i a b, A (Pi.single i 1) a b ≠ 0 → aux_decl_266 (aux_sym_3956 K d) (ω a) = aux_decl_266 (aux_sym_3956 K d) (ω i) * aux_decl_266 (aux_sym_3956 K d) (ω b) := by
  have l := σ.toAuxStruct291
  have aux_sym_3836 : ∀ ω ∈ aux_sym_2554 A, ∀ y, g *ᵥ ω *ᵥ y = ω *ᵥ g *ᵥ y := fun ω w y => by rw [mulVec_mulVec, ← (a2 ω w).eq, mulVec_mulVec]
  have aux_sym_2758 : ∀ y, ε *ᵥ ε *ᵥ y = ε *ᵥ y := fun y => by rw [mulVec_mulVec, σ.idem]
  have : ∀ a, ∃ ω ∈ aux_sym_2554 A, aux_decl_266 (aux_sym_3956 K d) ω ≠ 0 ∧ (d a = 0 → ω = 1) ∧ ∀ y ∈ aux_sym_7418 A d (· a), g *ᵥ ε *ᵥ y = ω *ᵥ ε *ᵥ y := fun a => by
    by_cases z : d a = 0
    · refine ⟨1, one_mem _, by rw [aux_eq_lem_3634 aux_eq_lem_7100]; exact one_ne_zero, fun _ => rfl, fun y p => ?_⟩
      rw [one_mulVec]
      exact Submodule.span_induction (p := fun v _ => g *ᵥ v = v) (by rintro _ ⟨ω, w, s, k, rfl⟩; rw [aux_sym_3836 ω w, f s k]) (mulVec_zero _)
        (fun _ _ _ _ p q => by rw [mulVec_add, p, q]) (fun _ _ _ p => by rw [mulVec_smul, p])
        (σ.aux_sym_9828 _ (aux_sym_2758 y) (by rw [aux_eq_lem_5397 σ.aux_sym_5619, σ.aux_sym_256.2 (z ▸ aux_iff_lem_1556.1 p d σ.aux_sym_4684), mulVec_zero]))
    have r := (σ.aux_sym_196 ex one_ne_zero z).1
    obtain ⟨ω, w, q⟩ := r _ (aux_mem_lem_2216 (fun c => σ.aux_lem_18354 a1 f) (aux_mem_lem_1260 a))
    refine ⟨ω, w, σ.aux_sym_1553 w fun y => ?_, fun y => (z y).elim, fun y p => ?_⟩
    · have := congrArg (fun B => g' *ᵥ B *ᵥ Pi.single a 1) y
      simp only [← mulVec_mulVec, aux_sym_294, aux_eq_lem_11262, if_pos z, one_smul, ← q, zero_mulVec, mulVec_zero] at this
      rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec] at this
      simpa using this
    · obtain ⟨φ, u, v⟩ := r y p
      rw [σ.aux_decl_401 p z, v, aux_sym_3836 φ u, q, l.aux_eq_lem_2951 u w]
  choose ω aux_sym_3055 aux_sym_2416 aux_sym_9490 aux_sym_4648 using this
  refine ⟨ω, fun a => ⟨aux_sym_3055 a, aux_sym_2416 a, aux_sym_9490 a, aux_sym_4648 a _ (aux_mem_lem_1260 a)⟩, fun i a b z => ?_⟩
  by_cases k : d i = 0 ∧ d b = 0
  · rw [aux_sym_9490 i k.1, aux_sym_9490 b k.2, aux_sym_9490 a (by rw [σ.aux_sym_4684.1 i a b z, k.1, k.2, add_zero]), aux_eq_lem_3634 aux_eq_lem_7100, one_mul]
  have aux_sym_2778 : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ aux_sym_7418 A d (· a) := aux_mem_lem_1383 (aux_mem_lem_1260 i) (aux_mem_lem_1260 b) fun c p => (p.1 i a b z).symm
  have y2 : ε *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := (not_and_or.1 k).elim
    (fun k => by rw [mulVec_mulVec, ← l.aux_eq_lem_2242 σ.aux_sym_5619, σ.aux_decl_401 (aux_mem_lem_1260 i) k]) fun k => by rw [← aux_eq_lem_5397 σ.aux_sym_5619, σ.aux_decl_401 (aux_mem_lem_1260 b) k]
  have h_step_28263 : A (ε *ᵥ Pi.single i 1) *ᵥ ε *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := by
    rw [l.aux_eq_lem_2242 σ.aux_sym_5619, ← mulVec_mulVec, aux_eq_lem_5397 σ.aux_sym_5619, y2, y2]
  have aux_sym_9215 := a1.aux_sym_1028 (ε *ᵥ Pi.single i 1) (ε *ᵥ Pi.single b 1)
  rw [aux_sym_4648 i _ (aux_mem_lem_1260 i), aux_sym_4648 b _ (aux_mem_lem_1260 b), l.aux_eq_lem_2242 (aux_sym_3055 i), ← mulVec_mulVec, aux_eq_lem_5397 (aux_sym_3055 b), h_step_28263, ← y2, aux_sym_4648 a _ aux_sym_2778, y2, mulVec_mulVec _ (ω i),
    ← sub_eq_zero, ← sub_mulVec] at aux_sym_9215
  have := σ.aux_sym_4696 _ (sub_mem (aux_sym_3055 a) (mul_mem (aux_sym_3055 i) (aux_sym_3055 b))) _ y2 (fun y => z (by simpa using congrFun y a)) aux_sym_9215
  rw [sub_mul, sub_eq_zero] at this
  have q : ∀ ω, aux_decl_266 (aux_sym_3956 K d) (ω * ε) = aux_decl_266 (aux_sym_3956 K d) ω := fun ω => by rw [aux_decl_266, mul_assoc, mul_assoc, σ.eq, aux_decl_266, mul_assoc]
  rw [← q, this, q, aux_eq_lem_12450 aux_eq_lem_7100 (Or.inl (σ.aux_sym_274 (aux_sym_3055 i)))]
theorem aux_sym_5458.aux_decl_290 (a : aux_sym_10576 A g) (e : g * g' = 1) (z : g *ᵥ h = h) {f : Fin n → Fin n} (p : ∀ a, g a (f a) ≠ 0) (k : aux_sym_4881 A h s)
    (q : A s = aux_sym_9322 K c) : A (g *ᵥ s) = aux_sym_9322 K (c ∘ f) := by
  have r := a s
  rw [q] at r
  obtain ⟨c', q'⟩ := σ.aux_sym_5505 _ ⟨aux_lem_2422 e r, fun b y => by
    have : A h *ᵥ g' *ᵥ b = 0 := by
      rw [← one_mulVec (A h *ᵥ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a.aux_sym_1028, z, mulVec_mulVec b, e, one_mulVec, y, mulVec_zero]
    rw [← one_mulVec b, ← e, ← mulVec_mulVec, ← a.aux_sym_1028, k.2 _ this, mulVec_zero]⟩
  rw [q'] at r ⊢
  refine congrArg _ (funext fun s => ?_)
  have := aux_sym_6188 r s (f s)
  rw [aux_sym_9322, aux_sym_9322, mul_diagonal, diagonal_mul, mul_comm] at this
  exact (Int.cast_injective (mul_right_cancel₀ (p s) this)).symm
end
theorem aux_lem_32921 {K : Type} [NormedField K] {a b : aux_sym_5046 n K} {c c' : ℝ} (p : aux_sym_8252 c a) (q : aux_sym_8252 c' b) : aux_sym_8252 (n * (c * c')) (a * b) := fun i j => by
  rw [Matrix.mul_apply]
  simpa using norm_sum_le_of_le Finset.univ fun k _ => norm_mul_le_of_le (p i k) (q k j)

variable {p : ℕ} [Fact p.Prime] {A : aux_sym_1473 n ℚ_[p]} {ε : aux_sym_5046 n ℚ_[p]} {h : aux_sym_3583 n ℚ_[p]} {d : Fin n → ℤ} (σ : aux_sym_5458 A ε h d) (ex : aux_sym_10278.expISupDef)
include σ ex
theorem aux_sym_5458.tor {ι : Type} {m m' : ι → aux_sym_5046 n ℚ_[p]} (a : ∀ i, aux_sym_10576 A (m i) ∧ m i * m' i = 1 ∧ (∀ ω ∈ aux_sym_2554 A, Commute ω (m i)) ∧
    ∀ s, aux_sym_4881 A h s → m i *ᵥ s = s) (b : aux_sym_10922 fun i => (1 - ε) * m i) :
    ∃ c : ι → Fin n → ℤ, (∀ i, aux_sym_358 (p : ℚ_[p]) (c i) ∈ aux_sym_3340 A ε) ∧ aux_sym_10922 fun i => aux_sym_358 (p : ℚ_[p]) (-c i + -c i) * m i := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : ∀ a, ∃ η ∈ aux_sym_235 A d, η ∈ aux_sym_2464 A p0 ∧ ∀ c ∈ aux_sym_235 A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b ∧ (∑ b, η b * η b = 0 → c a = 0) :=
    fun a => by
      by_cases z : d a = 0
      · exact ⟨0, zero_mem _, zero_mem _, fun c q => by simp [q.2 a z]⟩
      obtain ⟨η, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := (σ.aux_sym_196 ex p0 z).2
      exact ⟨η, aux_sym_1323, aux_sym_4257, fun c q => ⟨aux_sym_9620 c q, fun y => by
        have := (Finset.sum_mul_self_eq_zero_iff _ _).1 y a (Finset.mem_univ a); omega⟩⟩
  choose η h1 h2 h3 using this
  obtain ⟨C, hC⟩ := aux_decl_82 _ η h1 (fun c q a => h3 a c q) (Finset.univ.filter fun a => d a ≠ 0).card
  choose ω aux_sym_3055 aux_sym_2416 using fun i => σ.aux_sym_5205 ex (a i).1 (a i).2.1 (a i).2.2.1 (a i).2.2.2
  choose k hk using fun i => hC (fun a => (aux_decl_266 (aux_sym_3956 _ d) (ω i a)).valuation) ⟨fun s a b z => by
    simp only [aux_sym_2416 i s a b z, Padic.valuation_mul (aux_sym_3055 i s).2.1 (aux_sym_3055 i b).2.1], fun a z => by
      simp only [(aux_sym_3055 i a).2.2.1 z, aux_eq_lem_3634 aux_eq_lem_7100, Padic.valuation_one]⟩
  have c1 : ∀ i, ∑ a, k i a • η a ∈ aux_sym_235 A d := fun i => sum_mem fun a _ => zsmul_mem (h1 a) _
  have c2 : ∀ i, ∑ a, k i a • η a ∈ aux_sym_2464 A p0 := fun i => sum_mem fun a _ => zsmul_mem (h2 a) _
  obtain ⟨c, hc⟩ : ∃ c : ι → Fin n → ℤ, ∀ i, ∑ a, k i a • η a = c i := ⟨_, fun _ => rfl⟩
  simp only [hc] at c1 c2 hk
  refine ⟨c, fun i => σ.aux_decl_78 (c2 i) fun s t y _ => by simp [aux_sym_358, diagonal_apply, one_apply, (c1 i).2 s y], fun s t => ?_⟩
  have e : ∀ i, (aux_sym_358 (p : ℚ_[p]) (-c i + -c i) * m i) s t = (p : ℚ_[p]) ^ (-(2 * c i t)) * m i s t := fun i => by
    rw [aux_sym_358, diagonal_mul]
    by_cases y : c i s - c i t = 0
    · rw [Pi.add_apply, Pi.neg_apply, sub_eq_zero.1 y, two_mul, neg_add]
    · rw [σ.aux_lem_18354 (a i).1 (a i).2.2.2 (c1 i) s t y, mul_zero, mul_zero]
  have f := fun i => congrFun (aux_sym_3055 i t).2.2.2 s
  simp only [e]
  by_cases z : d t = 0
  · convert add_mem (aux_mem_lem_351 (ε s t)) (b s t) using 2 with i
    have := f i
    rw [(aux_sym_3055 i t).2.2.1 z, one_mulVec, mulVec_mulVec, ← ((a i).2.2.1 ε σ.aux_sym_5619).eq, mulVec_single_one, mulVec_single_one] at this
    rw [(c1 i).2 t z, Pi.add_apply]
    beta_reduce
    rw [sub_mul, one_mul, Matrix.sub_apply, show (ε * m i) s t = ε s t from this]
    simp
  have aux_sym_3759 := Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ t, z⟩ : t ∈ Finset.univ.filter fun a => d a ≠ 0)
  have q : ∀ ω, aux_decl_266 (aux_sym_3956 ℚ_[p] d) (ω * aux_sym_3956 _ d) = aux_decl_266 (aux_sym_3956 _ d) ω := fun ω => by rw [aux_decl_266, mul_assoc, mul_assoc, aux_eq_lem_7100, aux_decl_266, mul_assoc]
  convert aux_sym_1588 ((aux_sym_2554 A).toSubmodule.map (LinearMap.mulRight ℚ_[p] (aux_sym_3956 _ d))) (δ := aux_decl_266 (aux_sym_3956 _ d)) (Continuous.matrix_det
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const)) aux_sym_3759 aux_lem_10219
    (by rintro _ ⟨x, x1, rfl⟩ y; exact (q x).trans_ne (σ.aux_sym_1553 x1 y)) (g := fun i => (p : ℚ_[p]) ^ (-(2 * c i t)) • (ω i t * aux_sym_3956 _ d))
    (fun i => Submodule.smul_mem _ _ ⟨_, (aux_sym_3055 i t).1, rfl⟩) ⟨p ^ C, fun i => ?_⟩ s t using 2 with i
  · have := f i
    rw [σ.aux_decl_401 (aux_mem_lem_1260 t) z, mulVec_single_one, mulVec_single_one] at this
    beta_reduce
    rw [Matrix.smul_apply, aux_sym_3956, aux_sym_294, mul_diagonal, if_pos z, mul_one, show m i s t = ω i t s t from this, smul_eq_mul]
  have y := pow_ne_zero (Finset.univ.filter fun a => d a ≠ 0).card (zpow_ne_zero (-(2 * c i t)) p0)
  have := hk i aux_sym_3759 t
  show ‖aux_decl_266 _ _‖ ≤ _
  rw [aux_lem_10219, q, Padic.norm_eq_zpow_neg_valuation (mul_ne_zero y (aux_sym_3055 i t).2.1), Padic.valuation_mul y (aux_sym_3055 i t).2.1, Padic.valuation_pow,
    Padic.valuation_zpow, Padic.valuation_p]
  exact zpow_le_zpow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos) (by linarith)
theorem aux_sym_5458.aux_sym_216 (fx : auxDef_2040) (G : Subgroup (aux_sym_5046 n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, aux_sym_10576 A g.1 ∧ ∀ ω ∈ aux_sym_2554 A, Commute ω g.1)
    (g2 : ∀ g : (aux_sym_5046 n ℚ_[p])ˣ, g.1 ∈ aux_sym_3340 A ε → g ∈ G) (aux_sym_8244 : aux_sym_10922 fun g : G => (1 - ε) * g.1.1) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, aux_sym_8252 R g.1) → ∃ x ∈ aux_sym_3340 A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, aux_sym_8252 C (x * g.1 * x') := by
  have l := σ.toAuxStruct291
  have un : ∀ x ∈ aux_sym_3340 A ε, ∃ g : G, g.1.1 = x := fun x a => let ⟨y, _, e⟩ := aux_eq_lem_7765 a.1
    ⟨⟨⟨x, y, e, mul_eq_one_comm.1 e⟩, g2 _ a⟩, rfl⟩
  obtain ⟨P, u, u', m, v, v', fin, bu, bv, c⟩ := l.aux_sym_7269 σ.aux_sym_8744 G (fun g a => (g1 g a).1) fun j z s => by
    have k := (aux_lem_5456 σ.aux_sym_4684.1 z).smul s
    obtain ⟨g, e⟩ := un _ ⟨exp_mem_lem_15 (aux_lem_5456 σ.aux_sym_4684.1 z) s, by
      obtain ⟨c, e, -⟩ := aux_lem_14521 k
      have : (1 - ε) * s • A (Pi.single j 1) = 0 := by rw [mul_smul_comm, sub_mul, one_mul, ← l.aux_eq_lem_2242 σ.aux_sym_5619, σ.aux_decl_401 (aux_mem_lem_1260 j) z, sub_self, smul_zero]
      rw [e, mul_add, mul_add, ← mul_assoc, ← mul_assoc, this, mul_one, zero_mul, zero_mul, add_zero, add_zero]⟩
    exact ⟨g.1, g.2, by rw [e, map_smul]⟩
  choose U hU using fun g => un _ (σ.aux_decl_78 (Submonoid.subset_closure (l.aux_decl_95 (c g).hu.1 (aux_lem_32131 (c g).hu.2.1))) fun a b y z =>
    (c g).hu.2.1 a b (by simp [y, z]))
  choose V hV using fun g => un _ (σ.aux_decl_78 (Submonoid.subset_closure (l.aux_decl_95 (c g).aux_sym_6589.1 (aux_lem_32131 (c g).aux_sym_6589.2.1))) fun a b y z =>
    (c g).aux_sym_6589.2.1 a b (by simp [y, z]))
  have hm : ∀ g : G, aux_sym_10576 A g.1.1 := fun g => (g1 _ g.2).1
  have aux_sym_1850 : ∀ g : G, g.1.1 * g⁻¹.1.1 = 1 := fun g => g.1.mul_inv
  have aux_sym_2765 : ∀ a b : G, (a * b).1.1 = a.1.1 * b.1.1 := fun _ _ => rfl
  have aux_sym_10434 : ∀ g, ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 *ᵥ h = h := fun g => by
    have e : ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 = m g := by
      rw [aux_sym_2765, aux_sym_2765, (c g).eq, hV, ← hU, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (aux_sym_1850 _), one_mul, mul_assoc, mul_eq_one_comm.1 (c g).aux_sym_6589.2.2,
        mul_one]
    generalize (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w at e
    have : w.1.1 * A h = A h * w.1.1 := by
      rw [e, σ.aux_sym_8744]; ext a b
      rw [aux_sym_9322, mul_diagonal, diagonal_mul]
      by_cases z : d a = d b
      · rw [z, mul_comm]
      · rw [(c g).hm a b z, mul_zero, zero_mul]
    exact sub_eq_zero.1 (l.inj (by rw [map_sub, sub_eq_zero]; exact w.1.isUnit.mul_right_cancel ((hm w h).symm.trans this)))
  have : ∀ f : Fin n → Fin n, ∃ r : G, ∀ w : G, w.1.1 *ᵥ h = h → (∀ a, w.1.1 a (f a) ≠ 0) → ∀ s, aux_sym_4881 A h s → (r⁻¹ * w).1.1 *ᵥ s = s :=
    fun f => by
      by_cases k : ∃ r : G, r.1.1 *ᵥ h = h ∧ ∀ a, r.1.1 a (f a) ≠ 0
      · obtain ⟨r, r1, r2⟩ := k
        refine ⟨r, fun w a b s k => ?_⟩
        obtain ⟨c, q⟩ := σ.aux_sym_5505 s k
        rw [aux_sym_2765, ← mulVec_mulVec, show w.1.1 *ᵥ s = r.1.1 *ᵥ s from sub_eq_zero.1 (l.inj (by
          rw [map_sub, σ.aux_decl_290 (hm w) (aux_sym_1850 w) a b k q, σ.aux_decl_290 (hm r) (aux_sym_1850 r) r1 r2 k q, sub_self])), mulVec_mulVec,
          mul_eq_one_comm.1 (aux_sym_1850 r), one_mulVec]
      · exact ⟨1, fun w a b => (k ⟨w, a, b⟩).elim⟩
  choose r hr using this
  have : ∀ (w : G) a, ∃ b, w.1.1 a b ≠ 0 := fun w a => by
    by_contra! z
    have := aux_sym_6188 (aux_sym_1850 w) a a
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun b _ => by rw [z, zero_mul], one_apply_eq] at this
    exact zero_ne_one this
  choose f hf using this
  obtain ⟨w, hw⟩ : ∃ w : G → G, ∀ g, (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w g := ⟨_, fun _ => rfl⟩
  simp only [hw] at aux_sym_10434
  obtain ⟨t, t1, t2⟩ := σ.tor ex (m := fun g => ((r (f (w g)))⁻¹ * w g).1.1) (fun g => ⟨hm _, aux_sym_1850 _, (g1 _ (Subtype.mem _)).2,
    hr _ _ (aux_sym_10434 g) (hf _)⟩) fun a b => let ⟨C, e⟩ := aux_sym_8244 a b; ⟨C, fun g => e _⟩
  choose T hT using fun g => un _ (t1 g)
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have bi : ∀ {F : G → G}, aux_sym_10922 (fun g => (F g).1.1) → aux_sym_10922 fun g => (F g)⁻¹.1.1 := fun b => l.aux_lem_1390 (fun _ => hm _) (fun _ => aux_sym_1850 _) b
  obtain ⟨a, b, aux_sym_10261, aux_sym_1749, e⟩ : ∃ a b : G → G, aux_sym_10922 (fun g => (a g).1.1) ∧ aux_sym_10922 (fun g => (b g).1.1) ∧ ∀ g, g = a g * T g ^ 2 * b g := by
    refine ⟨fun g => (P g).1⁻¹ * U g * r (f (w g)), fun g => (T g)⁻¹ * (T g)⁻¹ * ((r (f (w g)))⁻¹ * w g) * (V g)⁻¹ * (P g).2⁻¹,
      ((bi (.fin (fin.image fun q => q.1.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)).mul (funext hU ▸ bu)).mul
        (.fin (finite_range fun f => (r f).1.1) fun g => ⟨_, rfl⟩), aux_sym_10922.mul (aux_sym_10922.mul ?_ (bi (funext hV ▸ bv)))
        (bi (.fin (fin.image fun q => q.2.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)), fun g => ?_⟩
    · convert t2 using 2 with g
      rw [← aux_lem_14930 p0, left_inv_eq_right_inv (by rw [hT, aux_lem_14930 p0, neg_add_cancel, aux_eq_lem_6622] : aux_sym_358 _ (-t g) * (T g).1.1 = 1) (aux_sym_1850 _)]
      rfl
    · beta_reduce
      generalize r (f (w g)) = R
      rw [← hw]; group
  obtain ⟨C1, aux_sym_1323⟩ := norm_iff_lem_23.1 aux_sym_10261
  obtain ⟨aux_sym_2246, aux_sym_1492⟩ := norm_iff_lem_23.1 (bi aux_sym_10261)
  obtain ⟨aux_sym_6164, aux_sym_4257⟩ := norm_iff_lem_23.1 aux_sym_1749
  obtain ⟨aux_sym_8862, aux_sym_9620⟩ := norm_iff_lem_23.1 (bi aux_sym_1749)
  obtain ⟨C, hC⟩ := fx _ n G (max (max C1 aux_sym_2246) (max aux_sym_6164 aux_sym_8862)) fun g k => ⟨_, (a ⟨g, k⟩).2, _, (T ⟨g, k⟩).2, _, (b ⟨g, k⟩).2,
    hT _ ▸ isDiag_diagonal _, congrArg Subtype.val (e ⟨g, k⟩), fun i j => le_max_of_le_left (le_max_of_le_left (aux_sym_1323 _ i j)),
    fun i j => le_max_of_le_left (le_max_of_le_right (aux_sym_1492 _ i j)), fun i j => le_max_of_le_right (le_max_of_le_left (aux_sym_4257 _ i j)),
    fun i j => le_max_of_le_right (le_max_of_le_right (aux_sym_9620 _ i j))⟩
  refine ⟨n * (n * (n * (aux_sym_8862 * aux_sym_2246) * C) * (n * (C1 * aux_sym_6164))), fun Δ k R => ?_⟩
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := hC Δ k R
  obtain ⟨y, rfl⟩ : ∃ y : G, z = y⁻¹.1 := ⟨⟨z, aux_sym_7014⟩⁻¹, rfl⟩
  obtain ⟨x, x1, aux_sym_9368⟩ := (hm (b y)⁻¹).aux_sym_255 (aux_sym_1850 _) (mul_mem (t1 y).1 (t1 y).1)
  have e1 : ((b y)⁻¹ * (T y * T y) * b y).1.1 = x := by rw [aux_sym_2765, aux_sym_2765, aux_sym_2765, hT, aux_sym_9368, mul_assoc, mul_eq_one_comm.1 (aux_sym_1850 _), mul_one]
  refine ⟨_, ⟨e1 ▸ x1, ?_⟩, _, aux_sym_1850 ((b y)⁻¹ * (T y * T y) * b y), fun g q => ?_⟩
  · have cm := fun g : G => ((g1 _ g.2).2 _ (sub_mem (one_mem _) σ.aux_sym_5619)).eq
    rw [aux_sym_2765, aux_sym_2765, aux_sym_2765, hT, ← mul_assoc, ← mul_assoc, cm, mul_assoc _ (1 - ε), ← mul_assoc (1 - ε), (t1 y).2, (t1 y).2, mul_assoc, cm,
      ← mul_assoc, mul_eq_one_comm.1 (aux_sym_1850 _), one_mul]
  · convert aux_lem_32921 (aux_lem_32921 (aux_lem_32921 (aux_sym_9620 y) (aux_sym_1492 y)) (aux_sym_619 g q)) (aux_lem_32921 (aux_sym_1323 y) (aux_sym_4257 y)) using 1
    have : ∀ a T b x : G, b⁻¹ * (T * T) * b * x * (b⁻¹ * (T * T) * b)⁻¹ =
        b⁻¹ * a⁻¹ * ((a * T ^ 2 * b)⁻¹⁻¹ * x * (a * T ^ 2 * b)⁻¹) * (a * b) := fun a T b x => by
      simp only [pow_two, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    have := this (a y) (T y) (b y) ⟨g, k q⟩
    rw [← e y] at this
    exact congrArg (fun g : G => g.1.1) this

end aux_sym_6671.aux_sym_2639.aux_sym_6424
