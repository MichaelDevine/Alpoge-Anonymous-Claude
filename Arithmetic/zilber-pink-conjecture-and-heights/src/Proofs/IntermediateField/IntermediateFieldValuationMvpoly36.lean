import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe2
import Proofs.LocalRing.LocalRingRingHomSubringLe

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6397
open Matrix aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4240 aux_sym_4958)

section
variable {m n : ℕ} {L : Type} [Field L] [CharZero L] {S : Fin m → ℂ} {X Z N : ℕ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L}

def aux_sym_7723 (E : IntermediateField (AuxNs187 T) L) (ev : aux_sym_4464 T →+* ℂ) (w : ValuationSubring ℂ) : Subring L where
  carrier := {f | ∃ α ∈ aux_decl_700 T, α ∈ E ∧ w.valuation (val ev α) = 1 ∧ α * f ∈ aux_decl_700 T}
  mul_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩
    refine ⟨α * β, mul_mem h1 aux_sym_5336, mul_mem h2 aux_sym_5555, ?_, ?_⟩
    · rw [aux_sym_3096.aux_lem_585 _ (aux_sym_3096.aux_mem_lem_2043 h1) (aux_sym_3096.aux_mem_lem_2043 aux_sym_5336), map_mul, h3, aux_sym_3657, one_mul]
    · rw [mul_mul_mul_comm]; exact mul_mem h4 aux_sym_9236
  add_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩
    refine ⟨α * β, mul_mem h1 aux_sym_5336, mul_mem h2 aux_sym_5555, ?_, ?_⟩
    · rw [aux_sym_3096.aux_lem_585 _ (aux_sym_3096.aux_mem_lem_2043 h1) (aux_sym_3096.aux_mem_lem_2043 aux_sym_5336), map_mul, h3, aux_sym_3657, one_mul]
    · have : α * β * (a + b) = β * (α * a) + α * (β * b) := by ring
      rw [this]; exact add_mem (mul_mem aux_sym_5336 h4) (mul_mem h1 aux_sym_9236)
  one_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using one_mem (aux_decl_700 T)⟩
  zero_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using zero_mem (aux_decl_700 T)⟩
  neg_mem' := by
    rintro a ⟨α, h1, h2, h3, h4⟩
    exact ⟨α, h1, h2, h3, by rw [mul_neg]; exact neg_mem h4⟩
variable {E : IntermediateField (AuxNs187 T) L} {ev : aux_sym_4464 T →+* ℂ} {w : ValuationSubring ℂ}

lemma mem_of_complex_lem_133 {k : ℕ} (hk : w.valuation (k : ℂ) = 1) {f : L} (h : k * f ∈ aux_decl_700 T) : f ∈ aux_sym_7723 E ev w :=
  ⟨k, natCast_mem _ k, natCast_mem _ k, by rwa [aux_sym_3096.aux_eq_lem_4], h⟩
lemma aux_mem_lem_1144 {f : L} (h : f ∈ aux_decl_700 T) : f ∈ aux_sym_7723 E ev w := mem_of_complex_lem_133 (k := 1) (by simp) (by simpa using h)
lemma aux_le_lem_7698 {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : auxDef_9977 T E ev w O) : aux_sym_7723 E ev w ≤ O.toSubring := by
  rintro f ⟨α, h1, h2, h3, h4⟩
  have a1 : O.valuation α = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (aux_sym_3096.aux_iff_lem_131.1 h1 O hT))
    (not_lt.1 fun c => (h α h1 h2 c).ne h3)
  have := (O.valuation_le_one_iff _).2 (aux_sym_3096.aux_iff_lem_131.1 h4 O hT)
  rw [map_mul, a1, one_mul] at this
  exact (O.valuation_le_one_iff _).1 this
lemma aux_le_lem_3276 (h : AuxNs400 S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) {f a b : L} (hf : f ∈ aux_sym_7723 E ev w) (ha : a ∈ aux_sym_4464 T)
    (hb : b ∈ aux_sym_4464 T) (e : f * b = a) : w.valuation (val ev a) ≤ w.valuation (val ev b) := by
  obtain ⟨α, h1, -, h3, h4⟩ := hf
  have : val ev (α * a) = val ev (α * f * b) := by rw [mul_assoc, e]
  rw [aux_sym_3096.aux_lem_585 _ (aux_sym_3096.aux_mem_lem_2043 h1) ha, aux_sym_3096.aux_lem_585 _ (aux_sym_3096.aux_mem_lem_2043 h4) hb] at this
  have t := congrArg w.valuation this
  rw [map_mul, map_mul, h3, one_mul] at t
  rw [t]; exact mul_le_of_le_one_left' (aux_sym_911 h w hw h4)
lemma aux_lt_lem_467 {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : auxDef_9977 T E ev w O) {f : L} (hf : f ∈ aux_sym_7723 E ev w)
    (hE : f ∈ E) (hq : f ∈ aux_sym_4464 T) (h0 : O.valuation f < 1) : w.valuation (val ev f) < 1 := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  have := h _ h4 (mul_mem h2 hE) (by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aux_sym_3096.aux_iff_lem_131.1 h1 O hT))).trans_lt h0)
  rwa [aux_sym_3096.aux_lem_585 _ (aux_sym_3096.aux_mem_lem_2043 h1) hq, map_mul, h3, one_mul] at this
lemma local_ring_lem_6 (h : AuxNs400 S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) : IsLocalRing ↥(aux_sym_7723 E ev w ⊓ E.toSubring) := by
  have k : ∀ (f : ↥(aux_sym_7723 E ev w ⊓ E.toSubring)) α, α ∈ aux_decl_700 T → α ∈ E → α * f ∈ aux_decl_700 T →
      w.valuation (val ev (α * f)) = 1 → IsUnit f := fun f α h1 h2 h4 e => by
    have aux_sym_1305 : (f : L) ≠ 0 := fun c => by simp [c] at e
    exact IsUnit.of_mul_eq_one ⟨(f : L)⁻¹, ⟨α * f, h4, mul_mem h2 f.2.2, e, by rwa [mul_inv_cancel_right₀ aux_sym_1305]⟩,
      E.inv_mem f.2.2⟩ (Subtype.ext (mul_inv_cancel₀ aux_sym_1305))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  obtain ⟨α, h1, h2, h3, h4⟩ := f.2.1
  rcases (aux_sym_911 h w hw h4).eq_or_lt with e | e
  · exact .inl (k f α h1 h2 h4 e)
  · have : α * ((1 - f : ↥(aux_sym_7723 E ev w ⊓ E.toSubring)) : L) = α - α * f := by push_cast; ring
    refine .inr (k _ α h1 h2 (this ▸ sub_mem h1 h4) ?_)
    rw [this, aux_sym_3096.aux_lem_432 _ (aux_sym_3096.aux_mem_lem_2043 h1) (aux_sym_3096.aux_mem_lem_2043 h4), Valuation.map_sub_eq_of_lt_left _ (h3 ▸ e), h3]
lemma eq_of_alg_hom_lem_45 (σ : L ≃ₐ[AuxNs187 T] L) (i : Fin (n + 1)) : σ (T i) = T i :=
  σ.commutes ⟨T i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
lemma aux_sym_6431 {O : ValuationSubring L} (hO : aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O) (i : Fin (n + 1)) : T i ∈ O := by
  simpa using (hO (MvPolynomial.X i)).1
lemma mem_of_mvpoly_alg_hom_lem_6 {O : ValuationSubring L} (hO : aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O) (σ : L ≃ₐ[AuxNs187 T] L)
    (i : Fin (n + 1)) : T i ∈ aux_sym_68 O σ := by
  change σ (T i) ∈ O
  rw [eq_of_alg_hom_lem_45]; exact aux_sym_6431 hO i

variable [IsAlgClosed L] [FiniteDimensional (AuxNs187 T) E] {O : ValuationSubring L}
lemma aux_lem_1556 (H : aux_sym_3096.auxDef_12188) (h : AuxNs400 S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O)
    {f : L} (hE : f ∈ E) {k : ℕ} (hf : T 0 ^ k * f ∈ aux_sym_7723 E ev w)
    (ht : ∀ σ : L ≃ₐ[AuxNs187 T] L, auxDef_9977 T E ev w (aux_sym_68 O σ) → σ f ∈ O) : f ∈ aux_sym_7723 E ev w := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  let φ : aux_decl_700 T →+* w := (ev.comp (Subring.inclusion fun _ => aux_sym_3096.aux_mem_lem_2043)).codRestrict w fun x => by
    have := aux_sym_911 h w hw x.2
    rw [aux_sym_3096.aux_lem_9595 _ (aux_sym_3096.aux_mem_lem_2043 x.2)] at this
    exact (w.valuation_le_one_iff _).1 this
  have hm : ∀ (a : L) (ha : a ∈ aux_decl_700 T), (⟨a, ha⟩ : aux_decl_700 T) ∈ (IsLocalRing.maximalIdeal w).comap φ ↔
      w.valuation (val ev a) < 1 := fun a ha => by
    rw [aux_sym_3096.aux_lem_9595 _ (aux_sym_3096.aux_mem_lem_2043 ha)]; exact w.valuation_lt_one_iff (φ ⟨a, ha⟩)
  have alg : Algebra.IsAlgebraic (AuxNs187 T) L := h.basis.isAlgebraic_field
  have : IsAlgClosure (AuxNs187 T) L := ⟨inferInstance, alg⟩
  obtain ⟨β, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := H n L T h.basis O E ((IsLocalRing.maximalIdeal w).comap φ) ⟨α * f, mul_mem h2 hE⟩ k
    inferInstance hO (by rw [mul_left_comm]; exact h4) fun ι hι => by
      let σ : L ≃ₐ[AuxNs187 T] L := AlgEquiv.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
      have e : ∀ b : E, σ b = ι b := fun b => ι.liftNormal_commutes L b
      have aux_sym_5344 : auxDef_9977 T E ev w (aux_sym_68 O σ) := fun a ha aux_sym_8030 c =>
        (hm a ha).1 (hι ⟨a, aux_sym_8030⟩ ha (e ⟨a, aux_sym_8030⟩ ▸ (comap_iff_of_ring_hom_lem_22 O _ a).1 c))
      rw [← e]
      change σ (α * f) ∈ O
      rw [map_mul]
      exact mul_mem (aux_sym_3096.aux_iff_lem_131.1 h1 _ (mem_of_mvpoly_alg_hom_lem_6 hO σ) : α ∈ aux_sym_68 O σ) (ht σ aux_sym_5344)
  refine ⟨β * α, mul_mem aux_sym_5336 h1, mul_mem β.2 h2, ?_, by rw [mul_assoc]; exact aux_sym_3657⟩
  rw [aux_sym_3096.aux_lem_585 _ (aux_sym_3096.aux_mem_lem_2043 aux_sym_5336) (aux_sym_3096.aux_mem_lem_2043 h1), map_mul, h3, mul_one]
  exact le_antisymm (aux_sym_911 h w hw aux_sym_5336) (not_lt.1 fun c => aux_sym_5555 ((hm _ aux_sym_5336).2 c))
lemma aux_sym_1801 (H : aux_sym_3096.auxDef_12188) (h : AuxNs400 S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O)
    {z q : L} (hz : z ∈ aux_sym_7723 E ev w) (hq : q ∈ aux_sym_7723 E ev w) (e : T 0 = z * q) {f : L} (hE : f ∈ E) {k : ℕ}
    (hf : z ^ k * f ∈ aux_sym_7723 E ev w)
    (ht : ∀ σ : L ≃ₐ[AuxNs187 T] L, O.valuation (σ z) < 1 → auxDef_9977 T E ev w (aux_sym_68 O σ) → σ f ∈ O) : f ∈ aux_sym_7723 E ev w := by
  refine aux_lem_1556 H h hw hO hE (k := k) ?_ fun σ aux_sym_5344 => ?_
  · rw [e, mul_pow, mul_right_comm]; exact mul_mem hf (pow_mem hq k)
  · have le := aux_le_lem_7698 (mem_of_mvpoly_alg_hom_lem_6 hO σ) aux_sym_5344
    rcases ((O.valuation_le_one_iff (σ z)).2 (le hz)).eq_or_lt with c | c
    · have := (O.valuation_le_one_iff (σ (z ^ k * f))).2 (le hf)
      rwa [map_mul, map_pow, map_mul, map_pow, c, one_pow, one_mul, O.valuation_le_one_iff] at this
    · exact ht σ c aux_sym_5344
end

theorem aux_lem_16658 (H : aux_sym_3096.auxDef_12188) : auxDef_9282 := by
  intro m n L _ _ _ S X Z T ξ ev N i₀ Q E _ O w ψ M h e h_step_6189 h_step_24260 h_step_51109 hO hN hw ht
  have x : ∀ i, ξ i ∈ aux_sym_7723 E ev w := fun i => mem_of_complex_lem_133 hN (h.hs i).1
  have q := aux_sym_3096.aux_sym_8037 _ x Q
  have z0 : ξ i₀ ≠ 0 := left_ne_zero_of_mul (e ▸ h.basis.1.ne_zero 0)
  have aux_sym_10749 := pow_ne_zero M z0
  have := aux_sym_1801 H h hw hO (x i₀) q e (div_mem h_step_24260 (pow_mem h_step_6189 M)) (k := M)
    (by rw [mul_div_cancel₀ _ aux_sym_10749]; exact aux_mem_lem_1144 h_step_51109) fun σ c aux_sym_5344 => by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_div₀, map_pow,
        div_le_one₀ (pow_pos (by simpa [zero_lt_iff] using z0) M)]
      refine (ht σ c aux_sym_5344).trans (pow_le_pow_left₀ zero_le' ?_ M)
      rw [← eq_of_alg_hom_lem_45 σ 0, e, map_mul, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (aux_le_lem_7698 (mem_of_mvpoly_alg_hom_lem_6 hO σ) aux_sym_5344 q))
  have r := aux_le_lem_3276 h hw this (aux_sym_3096.aux_mem_lem_2043 h_step_51109) (pow_mem (aux_mem_lem_2338 h i₀) M) (div_mul_cancel₀ _ aux_sym_10749)
  rwa [aux_sym_3096.aux_lem_531 _ (aux_mem_lem_2338 h i₀), h.aux_sym_4299, map_pow] at r

theorem aux_lem_31812 (aux_sym_10045 : intermediateFieldComplexCardDef) (deg : auxDef_13858) (H : aux_sym_3096.auxDef_12188) (sys : auxDef_11178) : mvpolyPrimeComplexDef_2 := by
  intro g M m n hM L _ _ _ I c₀ t τ τ' S X Z T ξ ev N l G v v' w O D hl ho ok gt z0 hN hw mm hO hz aux_sym_5344 ex
  have M0 : 0 < M := hM.2.1.choose_spec.1.1
  have h := D.mod
  obtain ⟨_, hs⟩ := aux_sym_10045 g M m n hM.1 M0
  obtain ⟨hζ, hU, -⟩ := hs L I c₀ S X Z T ξ ev N l G h D.two ho ok
  obtain ⟨_, hd⟩ := deg g M m n hM
  have fd := (hd L I c₀ S X Z T ξ ev N l G h D.two hl.pos ok).1
  obtain ⟨v2, aux_sym_8466⟩ := aux_sym_6978 w.valuation (by simpa using aux_sym_7145 w.valuation 2) (aux_sym_7145 w.valuation N) hN
  have aux_sym_9042 : w.valuation ((2 ^ g * N : ℕ) : ℂ) = 1 := by push_cast; rw [map_mul, map_pow, v2, aux_sym_8466]; simp
  have aux_sym_6713 : 2 ^ g * N ≠ 0 := by have := h.pos; positivity
  have x : ∀ i, ξ i ∈ aux_sym_7723 (G.K T ξ) ev w := fun i => mem_of_complex_lem_133 aux_sym_8466 (h.hs i).1
  have u1 : ∀ a, G.U a ∈ aux_sym_7723 (G.K T ξ) ev w := fun a => mem_of_complex_lem_133 aux_sym_9042 (by push_cast; exact (hU a).1)
  have aux_sym_8753 : ∀ a, G.U' a ∈ aux_sym_7723 (G.K T ξ) ev w := fun a => mem_of_complex_lem_133 aux_sym_9042 (by push_cast; exact (hU a).2)
  have aux_sym_1323 : ∀ a, G.U a ∈ aux_sym_4464 T := fun a => aux_mem_lem_694 aux_sym_6713 (by push_cast; exact (hU a).1)
  have aux_sym_1492 : ∀ a, G.U' a ∈ aux_sym_4464 T := fun a => aux_mem_lem_694 aux_sym_6713 (by push_cast; exact (hU a).2)
  have h_step_15380 : ∀ i, ξ i ∈ G.K T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, G.U a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, rfl⟩))
  have e2 : ∀ a, G.U' a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inr ⟨a, rfl⟩)
  have aux_sym_10624 := aux_mem_lem_2338 h
  rcases t with ⟨T', c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, pm, k, hk⟩ := ex rfl
    refine ⟨γ, pm, ⟨k, hk⟩, mm γ pm ⟨k, fun y => ?_⟩⟩
    have := aux_lt_lem_467 (aux_sym_6431 hO) aux_sym_5344 (sub_mem (u1 y) (mul_mem (pow_mem (x _) k) (aux_sym_8753 _)))
      (sub_mem (e1 y) (mul_mem (pow_mem (h_step_15380 _) k) (e2 _))) (sub_mem (aux_sym_1323 y) (mul_mem (pow_mem (aux_sym_10624 _) k) (aux_sym_1492 _))) (hk y)
    rwa [aux_sym_3096.aux_lem_432 _ (aux_sym_1323 y) (mul_mem (pow_mem (aux_sym_10624 _) k) (aux_sym_1492 _)), aux_sym_3096.aux_lem_585 _ (pow_mem (aux_sym_10624 _) k) (aux_sym_1492 _),
      aux_sym_3096.aux_lem_531 _ (aux_sym_10624 _), h.aux_sym_4299, (gt.2 _).1, (gt.2 _).2] at this
  · obtain ⟨N', s, hs, aux_sym_1545, hq⟩ := mm
    refine ⟨N', s, hs, aux_sym_1545, fun a => ?_⟩
    obtain ⟨-, a0, -, -, -, aux_sym_5944, hρ, -⟩ := D.ty
    obtain ⟨Q, -, aux_sym_1855⟩ := D.div
    obtain ⟨hτ, -, n0, -, -, rat⟩ := ok.loc
    obtain ⟨S0, aux_sym_3759⟩ := aux_lem_4344 sys hl.ne_zero hτ n0
    have S1 : aux_sym_10109 (2 * l) G.ζ G.U := of_ring_hom_lem_185 G.j G.j.injective (by
      simpa only [ok.root, fun a => (ok.sys a).1] using S0)
    have aux_sym_10678 : aux_sym_1148 (2 * l) G.U := fun a => (aux_sym_3759 a).imp fun m hm c => hm (by rw [← (ok.sys _).1, c, map_zero])
    have aux_sym_10856 : ξ I.z ≠ 0 := fun c => z0 (by rw [← h.aux_sym_4299, c, aux_sym_3096.aux_sym_290])
    have := local_ring_lem_6 (E := G.K T ξ) h hw
    let ι := {φ : G.K T ξ →ₐ[AuxNs187 T] L // ∃ σ : L ≃ₐ[AuxNs187 T] L, aux_sym_81 (G.K T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      auxDef_9977 T (G.K T ξ) ev w (aux_sym_68 O σ)}
    choose σ s1 s2 aux_sym_7098 using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, aux_sym_5344⟩⟩
    obtain ⟨η, D', k, aux_sym_1531, f, f1, f2, aux_sym_1305, aux_sym_2110⟩ := aux_sym_10752 S1 aux_sym_10678 (by exact_mod_cast ho)
      (aux_sym_7723 (G.K T ξ) ev w ⊓ (G.K T ξ).toSubring) two_ne_zero
      ⟨mem_of_complex_lem_133 (k := 2) (by simpa using v2) (by simpa using one_mem (aux_decl_700 T)), (G.K T ξ).inv_mem (ofNat_mem _ 2)⟩
      aux_sym_10856 a0 (fun a => ⟨u1 a, e1 a⟩) (fun V hV c hc => by
        obtain ⟨c', e, he⟩ := aux_ne_zero_lem_48 sys (dvd_trans (by norm_num) hM.1) M0 hl.ne_zero c
        have eq : G.U ((l : ℤ) • c) = G.ζ e * ξ (I.u c') := G.j.injective (by
          rw [map_mul, ok.root, (ok.sys _).1, he _ hτ _ n0, ← (rat c').1])
        have nz : c' ∉ Z' := fun m => hc (by rw [eq, aux_sym_5944 c' m, mul_zero])
        refine ⟨a' c', ?_⟩
        rw [eq, map_mul, aux_eq_lem_8904 _ S1 (by have := hl.pos; omega), one_mul, ← map_pow, (hρ c' nz).1, map_mul, map_pow,
          aux_eq_lem_5464 V (hV ⟨x _, h_step_15380 _⟩) (hV ⟨x _, h_step_15380 _⟩) (hρ c' nz).2, mul_one, zpow_natCast])
      (fun i : ι => aux_sym_68 O (σ i)) (fun i => le_trans inf_le_left (aux_le_lem_7698 (mem_of_mvpoly_alg_hom_lem_6 hO _) (aux_sym_7098 i)))
      (fun i => (comap_iff_of_ring_hom_lem_22 O _ _).2 (s2 i)) (fun f k hf hi => by
        have aux_sym_9634 : f ∈ G.K T ξ := by
          have := (G.K T ξ).div_mem hf.2 (pow_mem (h_step_15380 I.z) k)
          rwa [mul_div_cancel_left₀ _ (pow_ne_zero k aux_sym_10856)] at this
        refine ⟨aux_sym_1801 H h hw hO (x _) (aux_sym_3096.aux_sym_8037 _ x Q) aux_sym_1855 aux_sym_9634 hf.1 fun ρ c t => ?_, aux_sym_9634⟩
        have e : σ ⟨_, ρ, rfl, c, t⟩ f = ρ f := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c, t⟩) ⟨f, aux_sym_9634⟩
        rw [← e]; exact hi _) ((4 : ℤ) • a)
    have le := aux_le_lem_7698 (aux_sym_6431 hO) aux_sym_5344
    refine ⟨η, D', k, ⟨aux_sym_1531, ?_⟩, hq a η D' k ⟨aux_sym_1531, ?_⟩⟩
    · rw [← map_pow, ← aux_sym_2110, map_mul, map_pow, aux_eq_lem_5464 O (le f1.1) (le f2.1) (mul_inv_cancel₀ aux_sym_1305), one_mul]
    · have aux_sym_8407 := aux_le_lem_3276 h hw f1.1 (pow_mem (aux_sym_1323 _) D') (pow_mem (aux_sym_10624 _) k) aux_sym_2110
      have aux_sym_6691 := aux_le_lem_3276 h hw f2.1 (pow_mem (aux_sym_10624 I.z) k) (pow_mem (aux_sym_1323 ((4 : ℤ) • a + (2 * l : ℤ) • η)) D')
        (by rw [← aux_sym_2110, inv_mul_cancel_left₀ aux_sym_1305])
      have := le_antisymm aux_sym_8407 aux_sym_6691
      rwa [aux_sym_3096.aux_lem_531 _ (aux_sym_1323 _), aux_sym_3096.aux_lem_531 _ (aux_sym_10624 _), h.aux_sym_4299, (gt.2 _).1, map_pow, map_pow] at this

end aux_sym_9078.aux_sym_6397
