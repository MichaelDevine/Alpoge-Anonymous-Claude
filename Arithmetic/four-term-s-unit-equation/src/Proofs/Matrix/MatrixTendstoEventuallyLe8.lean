module

public import Proofs.Matrix.MatrixEuclideanTendstoLe
import Proofs.Matrix.MatrixNormExpEq
import Proofs.Matrix.MatrixDistNormLe
import Proofs.Matrix.MatrixEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat)

private theorem exp_le_lem_341 {x R c G : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R) (hc : 0 ≤ c) (hG : 0 < G) :
    x * Real.exp (Real.pi * R * c / G) ≤ x * Real.exp (7 * R * c / G) := by
  have : Real.pi ≤ 7 := Real.pi_le_four.trans (by norm_num)
  gcongr

theorem of_matrix_lem_338 {s R G : ℝ} (hG : 0 < G) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A) (m : Matrix κ ι ℚ) (b' : κ' → aux_sym_340 B)
    (a' : ι' → aux_sym_340 B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R) (hb : ∀ k, (b k).aux_sym_6549 ≤ R) (ha : ∀ i, (a i).aux_sym_6549 ≤ R)
    (hb' : ∀ k, (b' k).aux_sym_6549 ≤ R) (ha' : ∀ i, (a' i).aux_sym_6549 ≤ R) [Nonempty A] [Nonempty B] :
    let P := (aux_sym_5631 s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (aux_sym_5631 s b a m).ex F G * (aux_sym_5631 s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) :=
  ⟨AuxNs2819.matrix_le_lem_26 F b a m b' a' m' hG, (AuxNs2819.matrix_exp_le_of_norm_lem F b a m b' a' m' hG hR
    (fun k l => ((b k).norm_le_lem_305 l).trans (hb k)) (fun i l => ((a i).norm_le_lem_305 l).trans (ha i))
    (fun k l => ((b' k).norm_le_lem_305 l).trans (hb' k)) fun i l => ((a' i).norm_le_lem_305 l).trans (ha' i)).trans
    (exp_le_lem_341 (mul_nonneg (aux_sym_10314.aux_le_lem_863 ..) (aux_sym_10314.aux_le_lem_863 ..)) hR
      (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) hG)⟩

theorem aux_eq_lem_7883 (s G : ℝ) (t u : aux_sym_340 A) (t' u' : aux_sym_340 B) :
    (aux_sym_352 s (t.mul t') (u.mul u')).ex F G = (aux_sym_352 s t u).ex F G * (aux_sym_352 s t' u').ex F G :=
  AuxNs2819.aux_eq_lem_7883 F s G t u t' u'
theorem exp_of_matrix_lem_3 (s G c d : ℝ) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A) (m : Matrix κ ι ℚ) :
    (aux_sym_5631 s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (aux_sym_5631 s b a m).ex F G := add_comm d c ▸ exp_of_matrix_lem F b a m d c
theorem prod_eq_lem_54 {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)] (s G : ℝ)
    (t u : ∀ p, aux_sym_340 (A p)) :
    (aux_sym_352 s (aux_sym_340.aux_decl_151 t) (aux_sym_340.aux_decl_151 u)).ex F G = ∏ p, (aux_sym_352 s (t p) (u p)).ex F G := AuxNs2819.prod_eq_lem_54 F s G t u
theorem card_le_lem_194 {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G) (t : aux_sym_340 A)
    (a : ι → aux_sym_340 A) : (aux_sym_5631 s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (aux_sym_5631 s (fun _ : Unit => aux_sym_340.aux_decl_151 fun _ : P => t) (fun f : P → ι => aux_sym_340.aux_decl_151 fun p => a (f p))
        fun _ _ => 1).ex F G := AuxNs2819.card_le_lem_194 F hG t a
theorem aux_lem_4034 (s s' : ℝ) (t u : aux_sym_340 A) :
    (aux_sym_352 (s + s') t u).aux_sym_7606 ((aux_sym_352 s (aux_sym_340.aux_decl_189 A) u).mul ((aux_sym_352 s' t (aux_sym_340.aux_decl_189 A)).shift !₂[0, s])) :=
  AuxNs2819.aux_lem_4034 s s' t u

theorem aux_lem_16649 (s : ℝ) (τ u : aux_sym_340 A) : (aux_sym_352 s τ u).aux_sym_7606 ((aux_sym_352 s (aux_sym_340.aux_decl_189 A) u).mul
    ((aux_sym_352 0 τ (aux_sym_340.aux_decl_189 A)).shift !₂[0, s])) := by
  simpa only [add_zero] using aux_lem_4034 s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)] {𝒰 : Filter S} [𝒰.NeBot]
  {s : ℝ} {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {t : R → ∀ σ, aux_sym_340 (𝒜 σ)} {u' : C' → ∀ σ, aux_sym_340 (ℬ σ)} {t' : R' → ∀ σ, aux_sym_340 (ℬ σ)}

theorem AuxNs1708.mul (hs : 0 < s) {r : aux_sym_9784 C R} {r' : aux_sym_9784 C' R'} {r₂ : aux_sym_9784 (C × C') (R × R')} (h : AuxNs1708 F 𝒰 s u t r)
    (h' : AuxNs1708 F 𝒰 s u' t' r')
    (h₂ : AuxNs1708 F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : AuxNs641 𝒰 u) (ht : AuxNs641 𝒰 t) (hu' : AuxNs641 𝒰 u') (ht' : AuxNs641 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, ha, hb⟩ := MatrixTendstoNs.tendsto_nhds_le_lem_21 hu ht (fun i => (a i).c) fun k => (b k).c
  obtain ⟨ρ', h_step_39170, h_step_51736, ha', hb'⟩ := MatrixTendstoNs.tendsto_nhds_le_lem_21 hu' ht' (fun i => (a' i).c) fun k => (b' k).c
  have hP := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← MatrixNs2.aux_eq_lem_9218] at hP
  have hQ := (h b a m).mul (h' b' a' m')
  refine NNReal.coe_injective (le_antisymm ?_ ?_)
  · refine le_of_tendsto_of_tendsto hP (MatrixTendstoNs.tendsto_nhds_lem_161 (s := s) hQ (by simpa using hρ.add h_step_39170)
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ')))) ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact AuxNs2819.matrix_exp_le_of_norm_lem F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (h_step_51736 σ))
      (fun k l => (hb σ k l).trans (le_add_of_nonneg_right (h_step_51736 σ)))
      (fun i l => (ha σ i l).trans (le_add_of_nonneg_right (h_step_51736 σ)))
      (fun k l => (hb' σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      fun i l => (ha' σ i l).trans (le_add_of_nonneg_left (h0 σ))
  · refine le_of_tendsto_of_tendsto hQ hP ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact AuxNs2819.matrix_le_lem_26 F _ _ m _ _ m' hs

private theorem AuxNs1708.of_tendsto_eventually_lem_2 (hs : 0 < s) {r : aux_sym_9784 C R} (h : AuxNs1708 F 𝒰 s u t r) {τ t₀ : R} {ρ : S → ℝ}
    (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) (hY : ∀ᶠ σ in 𝒰, ∃ Y : aux_sym_10314, Y.T ≠ 0 ∧ Y.aux_sym_9299 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧ (t τ σ).aux_sym_7606 (AuxNs2819.aux_sym_5309 (t t₀ σ) Y)) : r.AuxNs1667 τ t₀ := by
  intro ι κ _ _ b a m c
  have e (k : R) (σ) : (fun o : Option κ => (t (o.elim ⟨k, c⟩ b).c σ).up (-(s * (o.elim ⟨k, c⟩ b).h))) =
      fun o => o.elim ((t k σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) :=
    funext fun o => by cases o <;> rfl
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (h _ a m)
    (MatrixTendstoNs.tendsto_nhds_lem_161 (s := s) (h _ a m) hρ (Real.log 2)) ?_)
  filter_upwards [hY] with σ ⟨Y, hY, aux_sym_6589, hq, hi⟩
  rw [e, e]
  refine (AuxNs2819.exp_log_le_of_matrix_lem_4 F hi hY (h0 σ) hq hs ..).trans (mul_le_mul_of_nonneg_right
    ((of_matrix_lem_235 ?_ (fun _ => aux_sym_340.aux_sym_7606.aux_sym_169 _) m).aux_lem_7908 F hs) (Real.exp_pos _).le)
  rintro (_ | k)
  exacts [(aux_sym_340.aux_sym_7606.aux_sym_169 _).up (add_le_of_nonpos_right aux_sym_6589), aux_sym_340.aux_sym_7606.aux_sym_169 _]

omit [𝒰.NeBot] in
private theorem eventually_norm_ne_zero_lem {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (aux_sym_340.aux_decl_189 _).aux_sym_7606 (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).aux_sym_5421 F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : aux_sym_10314, Y.T ≠ 0 ∧ Y.aux_sym_9299 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).aux_sym_6549) ∧ (t τ σ).aux_sym_7606 (AuxNs2819.aux_sym_5309 (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₀ hg
  obtain ⟨Y, hY, aux_sym_6589, hq, h⟩ := AuxNs2819.aux_lem_28127 F (t τ σ) (t τ σ).aux_le_lem_8747 (t τ σ).norm_le_lem_305
  exact ⟨Y, hY, aux_sym_6589.trans_le hg, hq, h.trans (AuxNs2819.aux_lem_14710 h₀ Y)⟩

theorem AuxNs1708.aux_sym_9202 (hs : 0 < s) {r : aux_sym_9784 C R} (h : AuxNs1708 F 𝒰 s u t r) (ht : AuxNs641 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (aux_sym_340.aux_decl_189 _).aux_sym_7606 (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).aux_sym_5421 F ≤ 0) : r.AuxNs1667 τ t₀ :=
  h.of_tendsto_eventually_lem_2 F hs (ht τ) (fun σ => (t τ σ).aux_le_lem_8747) (eventually_norm_ne_zero_lem F h₀ hg)

theorem AuxNs1708.aux_sym_5770 (hs : 0 < s) {aux_sym_2424 : C → ∀ σ, aux_sym_340 (𝒜 σ × ℬ σ)} {r₂ : aux_sym_9784 C (R × R')}
    (h : AuxNs1708 F 𝒰 s aux_sym_2424 (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : AuxNs641 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (aux_sym_340.aux_decl_189 _).aux_sym_7606 (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).aux_sym_5421 F ≤ 0) (k : R') :
    r₂.AuxNs1667 (τ, k) (t₀, k) :=
  h.of_tendsto_eventually_lem_2 F hs (ht τ) (fun σ => (t τ σ).aux_le_lem_8747) ((eventually_norm_ne_zero_lem F h₀ hg).mono
    fun _ ⟨Y, hY, aux_sym_6589, hq, hi⟩ => ⟨Y, hY, aux_sym_6589, hq, (hi.mul (aux_sym_340.aux_sym_7606.aux_sym_169 _)).trans (AuxNs2819.aux_lem_2261 ..)⟩)
theorem AuxNs1708.aux_sym_9144 (hs : 0 < s) {aux_sym_2424 : C → ∀ σ, aux_sym_340 (𝒜 σ × ℬ σ)} {r₂ : aux_sym_9784 C (R × R')}
    (h : AuxNs1708 F 𝒰 s aux_sym_2424 (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : AuxNs641 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (aux_sym_340.aux_decl_189 _).aux_sym_7606 (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).aux_sym_5421 F ≤ 0) (k : R) :
    r₂.AuxNs1667 (k, τ) (k, t₀) :=
  h.of_tendsto_eventually_lem_2 F hs (ht τ) (fun σ => (t' τ σ).aux_le_lem_8747) ((eventually_norm_ne_zero_lem F h₀ hg).mono
    fun _ ⟨Y, hY, aux_sym_6589, hq, hi⟩ => ⟨Y, hY, aux_sym_6589, hq, ((aux_sym_340.aux_sym_7606.aux_sym_169 _).mul hi).trans (AuxNs2819.aux_lem_15442 ..)⟩)

theorem AuxNs1445.AuxNs1667.aux_lem_29622 {r : aux_sym_9784 C R} {u u₀ : C} (h : r.aux_sym_159.AuxNs1667 u u₀) : r.matrixOptionDef_3 u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [MatrixNs2.eq_of_matrix_lem_71] using MatrixNs2.aux_lem_11526 h b a m c

end aux_sym_4249.AuxNs65
