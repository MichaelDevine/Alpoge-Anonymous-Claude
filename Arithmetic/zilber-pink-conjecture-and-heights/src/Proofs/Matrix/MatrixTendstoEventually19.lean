module

public import Proofs.Matrix.MatrixEuclideanTendstoLe3
import Proofs.Matrix.MatrixNormExpEq2
import Proofs.Matrix.MatrixDistNormLe2
import Proofs.Matrix.MatrixOptionEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι']
  [Fintype κ'] (F : Flat)

theorem of_matrix_lem_338 {s R G : ℝ} (hG : 0 < G) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A) (m : Matrix κ ι ℚ)
    (b' : κ' → aux_sym_340 B) (a' : ι' → aux_sym_340 B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R)
    (hb : ∀ k, (b k).aux_sym_6549 ≤ R) (ha : ∀ i, (a i).aux_sym_6549 ≤ R)
    (hb' : ∀ k, (b' k).aux_sym_6549 ≤ R) (ha' : ∀ i, (a' i).aux_sym_6549 ≤ R) [Nonempty A] [Nonempty B] :
    let P := (aux_sym_5631 s (fun k : κ × κ' => (b k.1).mul (b' k.2))
      (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (aux_sym_5631 s b a m).ex F G * (aux_sym_5631 s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  have n := aux_sym_340.norm_le_lem_305 (A := A)
  have n' := aux_sym_340.norm_le_lem_305 (A := B)
  refine ⟨AuxNs2819.matrix_le_lem_26 F b a m b' a' m' hG, ?_⟩
  refine (AuxNs2819.matrix_exp_le_of_norm_lem F b a m b' a' m' hG hR (fun k l => (n _ l).trans (hb k))
    (fun i l => (n _ l).trans (ha i)) (fun k l => (n' _ l).trans (hb' k))
    (fun i l => (n' _ l).trans (ha' i))).trans ?_
  have := Real.pi_le_four
  gcongr
  · exact mul_nonneg (aux_sym_10314.aux_le_lem_863 ..) (aux_sym_10314.aux_le_lem_863 ..)
  · linarith

theorem aux_eq_lem_7883 (s G : ℝ) (t u : aux_sym_340 A) (t' u' : aux_sym_340 B) :
    (aux_sym_352 s (t.mul t') (u.mul u')).ex F G = (aux_sym_352 s t u).ex F G * (aux_sym_352 s t' u').ex F G :=
  AuxNs2819.aux_eq_lem_7883 F s G t u t' u'
theorem exp_of_matrix_lem_3 (s G c d : ℝ) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A) (m : Matrix κ ι ℚ) :
    (aux_sym_5631 s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (aux_sym_5631 s b a m).ex F G := by
  rw [exp_of_matrix_lem, add_comm]
theorem prod_eq_lem_54 {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)]
    (s G : ℝ) (t u : ∀ p, aux_sym_340 (A p)) :
    (aux_sym_352 s (aux_sym_340.aux_decl_151 t) (aux_sym_340.aux_decl_151 u)).ex F G = ∏ p, (aux_sym_352 s (t p) (u p)).ex F G :=
  AuxNs2819.prod_eq_lem_54 F s G t u
theorem card_le_lem_194 {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G)
    (t : aux_sym_340 A) (a : ι → aux_sym_340 A) :
    (aux_sym_5631 s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (aux_sym_5631 s (fun _ : Unit => aux_sym_340.aux_decl_151 fun _ : P => t) (fun f : P → ι => aux_sym_340.aux_decl_151 fun p => a (f p))
        fun _ _ => 1).ex F G :=
  AuxNs2819.card_le_lem_194 F hG t a
theorem aux_lem_4034 (s s' : ℝ) (t u : aux_sym_340 A) : (aux_sym_352 (s + s') t u).aux_sym_7606
    ((aux_sym_352 s (aux_sym_340.aux_decl_189 A) u).mul ((aux_sym_352 s' t (aux_sym_340.aux_decl_189 A)).shift !₂[0, s])) :=
  AuxNs2819.aux_lem_4034 s s' t u

theorem aux_lem_16649 (s : ℝ) (τ u : aux_sym_340 A) : (aux_sym_352 s τ u).aux_sym_7606 ((aux_sym_352 s (aux_sym_340.aux_decl_189 A) u).mul
    ((aux_sym_352 0 τ (aux_sym_340.aux_decl_189 A)).shift !₂[0, s])) := by
  simpa using aux_lem_4034 s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
  {𝒰 : Filter S} [𝒰.NeBot] {s : ℝ} {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {t : R → ∀ σ, aux_sym_340 (𝒜 σ)}
  {u' : C' → ∀ σ, aux_sym_340 (ℬ σ)} {t' : R' → ∀ σ, aux_sym_340 (ℬ σ)}

theorem AuxNs1708.mul (hs : 0 < s) {r : aux_sym_9784 C R} {r' : aux_sym_9784 C' R'} {r₂ : aux_sym_9784 (C × C') (R × R')}
    (h : AuxNs1708 F 𝒰 s u t r) (h' : AuxNs1708 F 𝒰 s u' t' r')
    (h₂ : AuxNs1708 F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : AuxNs641 𝒰 u) (ht : AuxNs641 𝒰 t) (hu' : AuxNs641 𝒰 u') (ht' : AuxNs641 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C')
    (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, h_step_45238, h_step_34418⟩ := MatrixTendstoNs.tendsto_nhds_le_lem_21 hu ht (fun i => (a i).c) (b · |>.c)
  obtain ⟨ρ', h_step_39170, h_step_51736, h_step_17605, h_step_43849⟩ :=
    MatrixTendstoNs.tendsto_nhds_le_lem_21 hu' ht' (fun i => (a' i).c) (b' · |>.c)
  have l₂ := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← MatrixNs2.aux_eq_lem_9218] at l₂
  rw [← NNReal.coe_inj, NNReal.coe_mul]
  have l := (h b a m).mul (h' b' a' m')
  refine le_antisymm (le_of_tendsto_of_tendsto l₂ (MatrixTendstoNs.tendsto_nhds_lem_161 (s := s) l
    (hρ.add h_step_39170 |>.trans (by simp)) (Real.log (Fintype.card (ι × ι')) +
      Real.log (Fintype.card (κ × κ')))) ?_) (le_of_tendsto_of_tendsto l l₂ ?_) <;>
    filter_upwards [hA] with σ ⟨_, _⟩
  · exact AuxNs2819.matrix_exp_le_of_norm_lem F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (h_step_51736 σ))
      (fun k l => (h_step_34418 σ k l).trans (le_add_of_nonneg_right (h_step_51736 σ)))
      (fun i l => (h_step_45238 σ i l).trans (le_add_of_nonneg_right (h_step_51736 σ)))
      (fun k l => (h_step_43849 σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      (fun i l => (h_step_17605 σ i l).trans (le_add_of_nonneg_left (h0 σ)))
  · exact AuxNs2819.matrix_le_lem_26 F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs

private theorem AuxNs1708.of_tendsto_eventually_lem_2 (hs : 0 < s) {r : aux_sym_9784 C R} (h : AuxNs1708 F 𝒰 s u t r) {τ t₀ : R}
    {ρ : S → ℝ} (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ)
    (hY : ∀ᶠ σ in 𝒰, ∃ Y : aux_sym_10314, Y.T ≠ 0 ∧ Y.aux_sym_9299 F ≤ 0 ∧ (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧
      (t τ σ).aux_sym_7606 (AuxNs2819.aux_sym_5309 (t t₀ σ) Y)) : r.AuxNs1667 τ t₀ := by
  intro ι κ _ _ b a m c
  have e : ∀ (x : R) σ, (fun o : Option κ => (t (o.elim ⟨x, c⟩ b).c σ).up
      (-(s * (o.elim ⟨x, c⟩ b).h))) =
      fun o => o.elim ((t x σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) := by
    intro x σ; funext o; cases o <;> rfl
  have l := h (fun o => o.elim ⟨τ, c⟩ b) a m
  have l₀ := MatrixTendstoNs.tendsto_nhds_lem_161 (s := s) (h (fun o => o.elim ⟨t₀, c⟩ b) a m) hρ
    (Real.log 2)
  simp only [e] at l l₀
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto l l₀ ?_)
  filter_upwards [hY] with σ ⟨Y, hT, aux_sym_6589, hy, hi⟩
  refine (AuxNs2819.exp_log_le_of_matrix_lem_4 F hi hT (h0 σ) hy hs _ _ _ m).trans
    (mul_le_mul_of_nonneg_right (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (fun o => ?_) (fun _ => .aux_sym_169 _) m)
      hs) (by positivity))
  exact o.rec ((aux_sym_340.aux_sym_7606.aux_sym_169 _).up (by linarith)) fun _ => .aux_sym_169 _

omit [𝒰.NeBot] in
private theorem eventually_norm_ne_zero_lem {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (aux_sym_340.aux_decl_189 _).aux_sym_7606 (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).aux_sym_5421 F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : aux_sym_10314, Y.T ≠ 0 ∧ Y.aux_sym_9299 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).aux_sym_6549) ∧ (t τ σ).aux_sym_7606 (AuxNs2819.aux_sym_5309 (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₁ h₂
  obtain ⟨Y, hT, aux_sym_6589, hy, hi⟩ :=
    AuxNs2819.aux_lem_28127 F (t τ σ) (aux_sym_340.aux_le_lem_8747 _) (aux_sym_340.norm_le_lem_305 _)
  exact ⟨Y, hT, aux_sym_6589 ▸ h₂, hy, hi.trans (AuxNs2819.aux_lem_14710 h₁ Y)⟩

theorem AuxNs1708.aux_sym_9202 (hs : 0 < s) {r : aux_sym_9784 C R} (h : AuxNs1708 F 𝒰 s u t r) (ht : AuxNs641 𝒰 t)
    {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (aux_sym_340.aux_decl_189 _).aux_sym_7606 (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).aux_sym_5421 F ≤ 0) : r.AuxNs1667 τ t₀ :=
  h.of_tendsto_eventually_lem_2 F hs (ht τ) (fun _ => aux_sym_340.aux_le_lem_8747 _) (eventually_norm_ne_zero_lem F h₀ hg)

theorem AuxNs1708.aux_sym_5770 (hs : 0 < s) {aux_sym_2424 : C → ∀ σ, aux_sym_340 (𝒜 σ × ℬ σ)} {r₂ : aux_sym_9784 C (R × R')}
    (h : AuxNs1708 F 𝒰 s aux_sym_2424 (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : AuxNs641 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (aux_sym_340.aux_decl_189 _).aux_sym_7606 (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).aux_sym_5421 F ≤ 0)
    (k : R') : r₂.AuxNs1667 (τ, k) (t₀, k) :=
  h.of_tendsto_eventually_lem_2 F hs (ht τ) (fun _ => aux_sym_340.aux_le_lem_8747 _) <| (eventually_norm_ne_zero_lem F h₀ hg).mono
    fun _ ⟨Y, hT, aux_sym_6589, hy, hi⟩ =>
      ⟨Y, hT, aux_sym_6589, hy, (hi.mul (.aux_sym_169 _)).trans (AuxNs2819.aux_lem_2261 _ _ _)⟩
theorem AuxNs1708.aux_sym_9144 (hs : 0 < s) {aux_sym_2424 : C → ∀ σ, aux_sym_340 (𝒜 σ × ℬ σ)} {r₂ : aux_sym_9784 C (R × R')}
    (h : AuxNs1708 F 𝒰 s aux_sym_2424 (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : AuxNs641 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (aux_sym_340.aux_decl_189 _).aux_sym_7606 (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).aux_sym_5421 F ≤ 0)
    (k : R) : r₂.AuxNs1667 (k, τ) (k, t₀) :=
  h.of_tendsto_eventually_lem_2 F hs (ht τ) (fun _ => aux_sym_340.aux_le_lem_8747 _) <| (eventually_norm_ne_zero_lem F h₀ hg).mono
    fun _ ⟨Y, hT, aux_sym_6589, hy, hi⟩ =>
      ⟨Y, hT, aux_sym_6589, hy, ((aux_sym_340.aux_sym_7606.aux_sym_169 _).mul hi).trans (AuxNs2819.aux_lem_15442 _ _ _)⟩

theorem AuxNs1445.AuxNs1667.aux_lem_29622 {r : aux_sym_9784 C R} {u u₀ : C} (h : r.aux_sym_159.AuxNs1667 u u₀) :
    r.matrixOptionDef_3 u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [MatrixNs2.eq_of_matrix_lem_71] using MatrixNs2.aux_lem_11526 h b a m c

end aux_sym_4249.AuxNs65
