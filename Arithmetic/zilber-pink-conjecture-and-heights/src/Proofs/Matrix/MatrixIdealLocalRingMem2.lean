import Proofs.Polynomial.PolyMatrixDet94
import Proofs.MvPolynomial.MvpolyPolyMatrixLe19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4354
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4504 aux_sym_5566
open aux_sym_7836 (AuxNs4060)

variable {n l : ℕ} {H : AuxNs4060 n l} (σ : Std H)
include σ
theorem aux_sym_4428 {w : aux_sym_5046 n ℂ} (hm : aux_sym_10576 H.L w) {y y' d} (e : w *ᵥ y = y') (c : y ∈ submoduleDef_96 H ℂ {0}) (a : ad H.L ℂ y' = diagonal d)
    (r : ∀ i, H.wt i ≠ 0 → d i ≠ 0) : w ∈ aux_sym_7328 H ℂ {0} := fun z p i q => by
  obtain ⟨t, ht⟩ := σ.aux_eq_lem_10311 c
  have := congrFun (hm.aux_sym_1028 y z) i
  rw [e, a, mulVec_diagonal, show ad H.L ℂ y *ᵥ z = 0 from funext fun j => by
    rw [ht, aux_sym_92, mulVec_diagonal]
    exact mul_eq_zero.2 ((eq_or_ne (H.wt j) 0).imp (fun s => by simp [s, dotProduct]) (p j)), mulVec_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (r i q)
theorem aux_sym_7252 (c : ℕ) (k : Type) [Field k] [CharZero k] : AuxNs149 c (⊤ : Subring k) :=
  ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
open Classical in
theorem aux_sym_756 (aux_sym_9323 : aux_sym_5566.aux_sym_8373) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {x : aux_sym_3583 n k} (s : aux_sym_5784 (aux_sym_2498 H.L.c k x)) :
    ∃ r ∈ G H ⊤ (⊤ : Subring k), ∃ r' ∈ G H ⊤ (⊤ : Subring k), r * r' = 1 ∧ r *ᵥ x ∈ submoduleDef_96 H k {0} ∧ ∃ t, ad H.L k (r *ᵥ x) = aux_sym_92 H t ∧
      l ≤ (aux_sym_2498 H.L.c k x).charpoly.natTrailingDegree ∧ ((aux_sym_2498 H.L.c k x).charpoly.natTrailingDegree ≤ l →
        ∀ i, H.wt i ≠ 0 → (fun j => (H.wt i j : k)) ⬝ᵥ t ≠ 0) := by
  obtain ⟨c, -, hc⟩ := aux_sym_9323 n l H σ
  have γ := (aux_sym_9587 σ k).1
  obtain ⟨r, r1, r2⟩ := (hc ⊤ k (aux_sym_7252 σ c k)).2.1 x s
  rw [aux_sym_8422 γ.two] at r1
  obtain ⟨r', aux_sym_1252, aux_sym_8663, aux_sym_1726⟩ := γ.aux_lem_3476 r1
  obtain ⟨t, ht⟩ := σ.aux_eq_lem_10311 r2
  have q := finset_card_eq_zero_lem_5 (A := aux_sym_2498 H.L.c k x) aux_sym_1726 (show ad H.L k x * r' = r' * aux_sym_92 H t by
    rw [← ht, aux_sym_10576.aux_eq_lem_13733 (γ.aux_lem_22736 r1).2 aux_sym_8663, ← mul_assoc, ← mul_assoc, aux_sym_1726, one_mul])
  have u : (Finset.univ.filter fun i => H.wt i = 0) ⊆ Finset.univ.filter fun i => (fun j => (H.wt i j : k)) ⬝ᵥ t = 0 :=
    Finset.monotone_filter_right _ fun i _ p => by simp [p, dotProduct]
  rw [q]
  exact ⟨r, r1, r', aux_sym_1252, aux_sym_8663, r2, t, ht, σ.rank.ge.trans (Finset.card_le_card u), fun p i a b => a (Finset.mem_filter.1
    ((Finset.eq_of_subset_of_card_le u (p.trans σ.rank.ge)).ge (Finset.mem_filter.2 ⟨Finset.mem_univ i, b⟩))).2⟩
theorem aux_sym_216 (aux_sym_9323 : aux_sym_5566.aux_sym_8373) (F : Subfield ℂ) (g : aux_sym_5046 n F) (hg : g.map (algebraMap F ℂ) ∈ G H ⊤ (⊤ : Subring ℂ)) {P P' d} (e : P * P' = 1)
    (f : g.map (algebraMap F ℂ) * P = P * diagonal d) : ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧
      ∀ b ∈ G H ⊤ (⊤ : Subring ℂ), (∀ v, g.map (algebraMap F ℂ) *ᵥ v = v → b *ᵥ v = v) → ϱ⁻¹ * b * ϱ ∈ T H ⊤ := by
  classical
  obtain ⟨c, -, hc⟩ := aux_sym_9323 n l H σ
  obtain ⟨γ, -, μ⟩ := aux_sym_9587 σ ℂ
  obtain ⟨s, s1, t, t1, u, u1, s2, aux_sym_8463⟩ := (hc ⊤ ℂ (aux_sym_7252 σ c ℂ)).1 _ hg
  obtain ⟨s', aux_sym_7098, -, aux_sym_9858⟩ := γ.aux_lem_3476 s1
  obtain ⟨y₁, d₁, aux_sym_2778, y2, h_step_28263, -⟩ := γ.aux_decl_305
  obtain ⟨w, -, rfl⟩ := aux_sym_10.aux_sym_5469.1 t1
  have v1 := aux_sym_1803 e f aux_sym_9858 s2 aux_sym_8463 (aux_sym_5936 (ρ := 1) (aux_sym_449 ((aux_sym_10.aux_sym_4018 γ.toAuxStruct77).1 u1).2 fun v p => p.2)) (v := y₁) (funext fun i => by
    rw [aux_sym_10.aux_sym_2003, mulVec_diagonal]
    exact (eq_or_ne (H.wt i) 0).elim (fun p => by simp [p, aux_sym_10.aux_eq_lem_6508]) fun p => by rw [y2 i p, mul_zero])
  obtain ⟨y, aux_sym_9215, h_step_20990⟩ := aux_decl_192 (c := H.L.c) (g - 1) (v := s' *ᵥ y₁) (by rwa [eq_of_matrix_ring_hom_lem_19, iff_of_matrix_lem_22])
  rw [finset_card_eq_zero_lem_5 (A := aux_sym_2498 H.L.c ℂ _) (d := d₁) aux_sym_9858 (aux_sym_2778 ▸ ((γ.aux_lem_22736 aux_sym_7098).2 y₁).symm :)] at h_step_20990
  replace h_step_20990 := h_step_20990.trans ((Finset.card_le_card (Finset.monotone_filter_right _ fun i _ p => by_contra fun q =>
    (h_step_28263 i q).ne_zero p)).trans σ.rank.le)
  let k := algebraicClosure F ℂ
  have : IsAlgClosed k := (algebraicClosure.isAlgClosure F ℂ).isAlgClosed
  rw [← eq_of_matrix_ring_hom_lem_24 (algebraMap F k), aux_eq_lem_10227] at h_step_20990
  obtain ⟨r, r1, r', r2, aux_sym_1252, aux_sym_8663, t, aux_sym_1726, -, aux_sym_9842⟩ := aux_sym_756 σ aux_sym_9323 ((aux_lem_260 σ.aux_sym_9261).aux_decl_305 fun x p =>
    let ⟨_, _, _, _, _, _, _, _, q, _⟩ := aux_sym_756 σ aux_sym_9323 p; h_step_20990.trans q)
  let ψ := algebraMap k ℂ
  have two := (aux_sym_9587 σ k).1.two
  replace r1 : r.map ψ ∈ _ := aux_sym_6413 ψ two r1
  replace r2 : r'.map ψ ∈ _ := aux_sym_6413 ψ two r2
  have al : ∀ i j, IsAlgebraic F (r'.map ψ i j) := fun i j => mem_algebraicClosure_iff.1 (r' i j).2
  replace aux_sym_1252 : r.map ψ * r'.map ψ = 1 := by rw [← Matrix.map_mul, aux_sym_1252]; simp
  have z : ψ ∘ (r *ᵥ algebraMap F k ∘ y) = r.map ψ *ᵥ algebraMap F ℂ ∘ y := aux_eq_lem_724 ψ _ _
  replace aux_sym_8663 : r.map ψ *ᵥ algebraMap F ℂ ∘ y ∈ submoduleDef_96 H ℂ {0} := z ▸ fun i p => (congrArg ψ (aux_sym_8663 i p)).trans ψ.map_zero
  let χ : (Fin l → ℤ) →+ ℂ := .mk' (fun v => ψ ((fun j => (v j : k)) ⬝ᵥ t)) fun a b => by
    simp only [Pi.add_apply, Int.cast_add, dotProduct, add_mul, Finset.sum_add_distrib, map_add]
  replace aux_sym_1726 : ad H.L ℂ (r.map ψ *ᵥ algebraMap F ℂ ∘ y) = diagonal fun i => χ (H.wt i) :=
    z ▸ (aux_eq_lem_10227 (c := H.L.c) ψ _).symm.trans ((congrArg (Matrix.map · ψ) aux_sym_1726).trans (diagonal_map ψ.map_zero))
  replace aux_sym_9842 : ∀ i, H.wt i ≠ 0 → χ (H.wt i) ≠ 0 := fun i p => (map_ne_zero ψ).2 (aux_sym_9842 h_step_20990 i p)
  replace aux_sym_9215 := (aux_sym_9054 (algebraMap F ℂ)).2 aux_sym_9215
  rw [eq_of_matrix_ring_hom_lem_19, iff_of_matrix_lem_22] at aux_sym_9215
  have aux_sym_7006 : ∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → τ.toRingHom ∘ algebraMap F ℂ ∘ y = algebraMap F ℂ ∘ y := fun τ p => funext fun i => p _
  clear z h_step_20990
  generalize algebraMap F ℂ ∘ y = Y, r.map ψ = R, r'.map ψ = ϱ at *
  have aux_sym_6830 : ϱ *ᵥ R *ᵥ Y = Y := by rw [mulVec_mulVec, mul_eq_one_comm.1 aux_sym_1252, one_mulVec]
  refine ⟨ϱ, r2, al, fun τ p => ?_, fun b p q => ?_⟩ <;> rw [inv_eq_left_inv aux_sym_1252]
  · have m : R * ϱ.map τ.toRingHom ∈ _ := mul_mem r1 (aux_sym_6413 τ.toRingHom γ.two r2)
    have m' : R.map τ.toRingHom * ϱ ∈ _ := mul_mem (aux_sym_6413 τ.toRingHom γ.two r1) r2
    obtain ⟨ω, hω⟩ := γ.aux_sym_176 μ (γ.aux_lem_22736 m).2 (g' := R.map τ.toRingHom * ϱ)
      (aux_sym_10.aux_eq_lem_16063 aux_sym_1252 (by rw [← Matrix.map_mul, mul_eq_one_comm.1 aux_sym_1252]; simp))
      (aux_sym_4428 σ (γ.aux_lem_22736 m).2 (y := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, ← aux_eq_lem_724, aux_sym_6830, aux_sym_7006 τ p])
        (fun i q => (congrArg τ (aux_sym_8663 i q)).trans τ.map_zero) aux_sym_1726 aux_sym_9842)
      (aux_sym_4428 σ (γ.aux_lem_22736 m').2 (y' := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, aux_sym_6830, aux_eq_lem_724, aux_sym_7006 τ p]) aux_sym_8663
        ((aux_eq_lem_10227 (c := H.L.c) _ _).symm.trans ((congrArg (Matrix.map · τ.toRingHom) aux_sym_1726).trans (diagonal_map τ.toRingHom.map_zero)))
        fun i q => (map_ne_zero τ.toRingHom).2 (aux_sym_9842 i q))
    exact ⟨m, fun j q => (hω.ex γ.toAuxStruct77 m j).imp fun i s => hω.aux_sym_139 q s.1⟩
  · have m := mul_mem (mul_mem r1 p) r2
    refine mem_of_subring_lem_5 σ χ (fun i s m m0 => smul_ne_zero m0.ne' (aux_sym_9842 i s)) m fun a a' s => mul_left_cancel₀ s ?_
    have := congrFun₂ ((γ.aux_lem_22736 m).2 (R *ᵥ Y)) a a'
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_sym_6830, q Y aux_sym_9215, aux_sym_1726, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm
theorem ring_hom_subring_eq_of_alg_hom_lem (aux_sym_9323 : aux_sym_5566.aux_sym_8373) (F : Subfield ℂ) {κ : Type} [Fintype κ] (j : Option κ → aux_sym_5046 n ℂ)
    (m : ∀ a, j a ∈ G H ⊤ ⊤ ⊓ MonoidHom.mrange (algebraMap F ℂ).mapMatrix) (cm : ∀ a b, j a * j b = j b * j a) (s : ∀ a, aux_sym_5784 (j a))
    {p : ℕ} (v : aux_sym_7836.AuxNs5604 p) (hp : n + 1 < p) (aux_sym_10648 : ∀ a i i', v.ν (((j (some a) - 1) ^ n) i i') ≤ (p : ℝ)⁻¹) :
    ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧ ∀ a, ϱ⁻¹ * j a * ϱ ∈ T H ⊤ := by
  obtain ⟨P, P', d, u, f⟩ := matrix_eq_lem_291 j cm s
  obtain ⟨_, ⟨g1, g, rfl⟩, γ, g2, aux_sym_8244⟩ := aux_sym_4646 _ (m none) (f none) (fun a => j (some a)) (fun a => d (some a)) Finset.univ fun a _ =>
    ⟨m _, f _, fun i _ => eq_of_prime_lem_60 v.aux_sym_2268 v.hp.1 v.hp.2 hp (aux_le_lem_6607 v.aux_sym_2268 u (aux_eq_lem_11725 (aux_eq_lem_10133 (f _)) n) (aux_sym_10648 a) i)⟩
  obtain ⟨ϱ, r1, r2, aux_sym_1252, aux_sym_8663⟩ := aux_sym_216 σ aux_sym_9323 F g g1 u g2
  refine ⟨ϱ, r1, r2, aux_sym_1252, fun a => aux_sym_8663 _ (m a).1 fun v t => iff_of_matrix_lem_22.1 (aux_eq_zero_lem_1367 u (aux_eq_lem_10133 g2) (aux_eq_lem_10133 (f a))
    (fun i s => sub_eq_zero.2 ?_) (iff_of_matrix_lem_22.2 t))⟩
  cases a
  exacts [(aux_sym_8244 i (sub_eq_zero.1 s)).1, (aux_sym_8244 i (sub_eq_zero.1 s)).2 _ (Finset.mem_univ _)]
omit σ
theorem aux_sym_8326 {p : ℕ} (e : Loc p) (w : idealDef e.W e.ϖ) (a : e.K) (q : e.v.ν a < 1) : e.v.ν a ≤ (p : ℝ)⁻¹ := by
  obtain ⟨-, aux_sym_6643, aux_sym_3055⟩ := w
  have m : ∀ a : e.K, a ∈ e.W ↔ e.v.ν a ≤ 1 := fun a => e.aux_sym_3482 a
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (aux_sym_3055.le ((IsLocalRing.mem_maximalIdeal ⟨a, (m a).2 q.le⟩).2 fun z => by
    obtain ⟨u, hu⟩ := z.exists_left_inv
    have : u.1.1 * a.1 = 1 := congrArg (fun x : e.W => x.1.1) hu
    have := congrArg e.v.ν this
    rw [map_mul, map_one] at this
    exact this.not_lt (mul_lt_one_of_nonneg_of_lt_one_right ((m _).1 u.2) (e.v.ν.nonneg _) q)))
  rw [← show u.1.1 * e.ϖ.1.1 = a.1 from congrArg (fun x : e.W => x.1.1) hu, map_mul, e.hϖ, ← e.v.hp.2]
  exact mul_le_of_le_one_left (e.v.ν.nonneg _) ((m _).1 u.2)
theorem tor (aux_sym_9323 : aux_sym_5566.aux_sym_8373) (aux_sym_7314 : auxDef_6781) : auxDef_11570 := fun s => ⟨s.s.N + 1, Nat.succ_pos _, fun p e he hp b S hb aux_sym_6682 fb hS => by
  subst he
  have σ := e.hH.1
  obtain ⟨aux_sym_3055, -, -, -, -, -, -, aux_sym_2416⟩ := aux_sym_7314.2 p e
  have aux_sym_10449 : G e.H ⊤ e.W.toSubring ≤ G e.H ⊤ ⊤ :=
    sup_le (aux_sym_10381 fun ν u _ _ => aux_lem_7219 (aux_mem_lem_1549 ν trivial trivial)) (aux_sym_2393 fun i a b _ _ => aux_mem_lem_2281 a b trivial)
  let j : Option S → aux_sym_5046 e.s.N e.K := fun a => a.elim b Subtype.val
  have hj : ∀ a, j a ∈ G e.H ⊤ ⊤ ∧ aux_sym_4504.aux_sym_8373 (j a) ∧ (j a).map e.σ = j a := by
    rintro (_ | ⟨a, m⟩)
    exacts [⟨hb, aux_sym_6682, fb⟩, ⟨aux_sym_10449 (hS a m).1, (hS a m).2.1, (hS a m).2.2.1⟩]
  have cm : ∀ a a', j a * j a' = j a' * j a := by
    rintro (_ | ⟨a, m⟩) (_ | ⟨a', m'⟩)
    exacts [rfl, (hS a' m').2.2.2.1.symm, (hS a m).2.2.2.1, (hS a m).2.2.2.2.1 a' m']
  obtain ⟨ϱ, r1, r2, aux_sym_1252, aux_sym_8663⟩ := ring_hom_subring_eq_of_alg_hom_lem σ aux_sym_9323 (e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) (fun a => (j a).map e.K.subtype)
    (fun a => ⟨aux_sym_6413 e.K.subtype two_ne_zero.isUnit (hj a).1, of fun i i' => ⟨j a i i', (j a i i').2,
      (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ (hj a).2.2 i i'))⟩, Matrix.ext fun _ _ => rfl⟩)
    (fun a a' => by rw [← Matrix.map_mul, cm, Matrix.map_mul]) (fun a => of_matrix_ring_hom_lem_7 _ (hj a).2.1) e.v hp fun a i i' => by
      rw [← eq_of_matrix_ring_hom_lem_19, ← Matrix.map_pow]; exact aux_sym_8326 e aux_sym_3055 _ ((hS _ a.2).2.2.2.2.2 i i')
  refine ⟨ϱ, ⟨r1, r2, fun τ t => aux_sym_1252 τ fun a => sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_))⟩,
    ⟨fb, aux_sym_8663 none⟩, fun a m => ⟨(hS a m).2.2.1, aux_sym_8663 (some ⟨a, m⟩)⟩⟩
  obtain ⟨x, hx⟩ := (aux_sym_2416 ⟨a.1, a.2.1⟩).1 (Subtype.ext ((e.hK.1 _).trans a.2.2)) ε ε0
  rw [show τ a - a = τ (a - x) - (a - x) by simp, zero_add]
  exact (aux_decl_65 e.v.aux_sym_2268 ε0.le).sub_mem ((t _).trans_le hx.le) hx.le⟩

end aux_sym_6671.aux_sym_4354
