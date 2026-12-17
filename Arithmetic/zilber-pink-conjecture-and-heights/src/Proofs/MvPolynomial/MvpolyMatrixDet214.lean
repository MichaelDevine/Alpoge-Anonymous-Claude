import Proofs.MvPolynomial.MvpolyPolyMatrix208
import Proofs.Matrix.MatrixDetSubmoduleEq51
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix74
import Proofs.General.AuxLeLemmas198
import Proofs.Polynomial.PolyCoprimeComplexLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_532
open Matrix Finset aux_sym_6671.L
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_11009 Pair matrixDef_334 aux_sym_8415 aux_sym_2678)
open aux_sym_10278 (aux_sym_3395 AuxNs2478 AuxStruct249 MatrixStruct4 aux_sym_9701 aux_sym_4416 AuxNs4985 AuxNs882 AuxNs200 aux_sym_10258)
open aux_sym_10278.A aux_sym_6529 aux_sym_6529.aux_sym_7990
open aux_sym_6529.AuxStruct26 hiding M
open aux_sym_4729 (AuxNs4330 aux_sym_1701 aux_sym_4554)

def auxDef_3924 : Prop := ∀ D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ n R, aux_sym_4729.aux_sym_6058 R → n ≤ R → m₀ ≤ R → AuxStruct54.n D₀ ≤ R →
  (∀ k, AuxNs4330 R (ρ₀ k)) → AuxNs4330 R a₀ → AuxNs4330 R φ₀ → AuxNs4330 R φ₁ → AuxStruct249 (D := D₀) (m := m₀) ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀ →
  MatrixStruct4 D₀ (t₀ i) H₀ φ₀ c₀ → AuxNs200 H₀ y' s₀ → MatrixStruct4 H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ AuxNs4985 ρ₀ a₀ φ₀, b * aux_sym_9701 e₁ = aux_sym_9701 e₁ * b) →
  aux_sym_4729.aux_sym_5021.AuxNs6530 R ρ₀ h_step_36782 a₀ (aux_sym_816 φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∃ c ≤ aux_sym_4729.A 23 R, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → aux_sym_8586 (m := m) ρ ψ a z (aux_sym_816 ι y₀) t e X q → aux_sym_6097 ρ ψ a z ι ρ₀ h_step_36782 a₀ z₀ e₀ e X → AuxNs2478 D X α →
    l * α = α * t i → aux_sym_1065 ρ ψ a (aux_sym_1372 α) (e i) e' → matrixDef_334 X e' → MatrixStruct4 D l H φ (aux_sym_816 (α * ι) c₀) → matrixDef_334 1 φ → φ * ι' = α * ι * φ₀ →
    aux_sym_8415 H₀ H ι' X X → aux_sym_2678 H ι' s₀ s → aux_sym_10258 H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : aux_sym_5046 m ℤ) A, 0 < N →
      A = (fun x => aux_sym_816 φ x + aux_sym_816 (α * ι) c₀) '' W.aux_sym_4831 H (aux_sym_1372 l') → ∀ x ∈ A, ∀ x' ∈ A, aux_sym_2711 (d * N) g 1 → (aux_sym_7836.aux_sym_3395 g)ᵀ * ψ * aux_sym_7836.aux_sym_3395 g = ψ →
      aux_sym_7836.aux_sym_3395 g * (1 - e') = 1 - e' → aux_sym_1372 (aux_sym_7836.aux_sym_3395 g) * (aux_sym_3313 ρ z x * aux_sym_1372 e') = aux_sym_3313 ρ z x' * aux_sym_1372 e' * aux_sym_1372 (aux_sym_7836.aux_sym_3395 g) →
      ∃ γ ∈ D.aux_sym_5807 N, aux_sym_3395 γ * l = l * aux_sym_3395 γ ∧ aux_sym_47 γ '' A = A ∧ aux_sym_47 γ x = x' ∧
        ∀ y, aux_sym_816 l y = y → aux_sym_1372 (aux_sym_7836.aux_sym_3395 g) * (aux_sym_3313 ρ z y * aux_sym_1372 e') = aux_sym_3313 ρ z (aux_sym_47 γ y) * aux_sym_1372 e' * aux_sym_1372 (aux_sym_7836.aux_sym_3395 g)

theorem aux_sym_10103 {R : ℕ} {q : ℚ} (h : aux_sym_1701 R q) : aux_sym_4554 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, aux_sym_4729.K.AuxNs6209.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := aux_sym_4729.K.AuxNs6209.aux_decl_130 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ aux_sym_4729.K.AuxNs6209.den p1 c' e']
theorem aux_sym_9478 (k R : ℕ) : aux_sym_3620.E k R ≤ aux_sym_4729.A k R := by
  have t : ∀ x j, aux_sym_3620.aux_sym_8248 j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [aux_sym_3620.aux_eq_lem_13993, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [aux_sym_3620.aux_eq_lem_13095, aux_sym_4729.AuxNs4961.aux_eq_lem_3028]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (aux_sym_3620.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
theorem aux_le_lem_6305 {Q c n m : ℕ} (g : aux_sym_4729.aux_sym_6058 Q) (h : c ≤ aux_sym_3620.E 22 Q) (u : n ≤ Q) (v : m ≤ Q) :
    (c.factorial + Q.factorial + 2 * (m * n) + 2 + 2) * (n + 9) * 2 * c * 13 ≤ aux_sym_4729.A 23 Q :=
  (aux_sym_3620.aux_sym_302 g (aux_sym_3620.Le.mono (j := 10) (.mul (.mul (.mul (.mul (.add (.add (.add (.add (.aux_lem_357 (.aux_decl_256 h)) (.aux_lem_357 (.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 22 Q))))
    (.mul .aux_sym_373 (.mul (.aux_decl_256 (aux_sym_3620.aux_sym_8093 22 v)) (.aux_decl_256 (aux_sym_3620.aux_sym_8093 22 u))))) .aux_sym_373) .aux_sym_373) (.add (.aux_decl_256 (aux_sym_3620.aux_sym_8093 22 u)) .aux_sym_373)) .aux_sym_373) (.aux_decl_256 h))
    .aux_sym_373))).trans (aux_sym_9478 23 Q)
section
variable {D H H' : AuxStruct54} {m Q : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a f : aux_sym_5046 m ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {Ψ h_step_17131 : aux_sym_5046 m (MvPolynomial (Fin m × Fin m) ℚ)}
variable (ρ ψ a f φ φ') in
abbrev aux_sym_8763 := aux_sym_8003 ψ a f (Algebra.adjoin ℚ (aux_sym_4881 ρ a φ)) (Subalgebra.centralizer ℚ (aux_sym_4881 ρ a (φ * φ'))) ![LinearMap.range (aux_sym_6863 ρ),
  LinearMap.range (aux_sym_6863 ρ ∘ₗ (φ * φ').mulVecLin)]
def aux_sym_2926 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
theorem aux_lem_6832 {y : aux_sym_3583 D.n ℝ} (F : aux_sym_8763 ρ ψ a f φ φ' h_step_17131) (hΨ : aux_sym_2926 (fun U : AuxNs882 ρ ψ a y (φ * φ') f => U.ext) Ψ) : aux_sym_8763 ρ ψ a f φ φ' Ψ := by
  refine ⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, fun g g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654 => ?_⟩
  have sk := F.fx.sk
  have aux_sym_5426 := F.aux_sym_2758.2.2
  have cm : ∀ {H : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (aux_sym_4881 ρ a φ) ↔ aux_sym_9701 b ∈ AuxNs4985 ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map aux_injective_lem_345⟩).trans aux_iff_lem_554.symm
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106⟩ := hΨ g _ rfl (sk.aux_sym_3790.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (aux_sym_9701 f, aux_sym_9701 f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (aux_sym_9701 f, aux_sym_9701 f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (aux_sym_8244 _ (mul_mem (mul_mem aux_sym_5426 r) aux_sym_5426) (by simp only [← mul_assoc, F.aux_sym_2758.1, mul_assoc _ f f])).eq)
    (submodule_subalgebra_mem_lem (aux_iff_lem_554.1 r))) aux_sym_10718 aux_sym_1654
  refine ⟨h1, h2, sk.aux_sym_3790.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (aux_sym_9701 1 *ᵥ fun i => x i)
    rw [complex_eq_lem_352, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, aux_eq_lem_8227 i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := aux_sym_10106 fun i => x i
  rw [complex_eq_lem_352] at r
  exact ⟨_, alg_hom_sum_mem_of_submodule_lem (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem aux_lem_5564 (lin : matrixCardDef_3) (g : aux_sym_4729.aux_sym_6058 Q) (mQ : m ≤ Q) (aux_sym_10281 : D.n ≤ Q) (hQ : H.n ≤ Q) (hQ' : H'.n ≤ Q) (h_step_24769 : ∀ k, AuxNs4330 Q (ρ k)) (aux_sym_6198 : AuxNs4330 Q a)
    (h_step_47868 : AuxNs4330 Q φ) (h_step_2487 : AuxNs4330 Q φ') (aux_sym_3644 : AuxNs4330 Q f) (h_step_35557 : ∀ i j, aux_sym_4729.AuxNs30 Q (Ψ i j)) (F : aux_sym_8763 ρ ψ a f φ φ' Ψ)
    (hS : B a = Algebra.adjoin ℚ (insert a (Set.range ρ))) : ∃ c ≤ aux_sym_3620.E 22 Q, aux_sym_2926 (fun _ : True => submodule_lt_lem F hS) c := by
  replace g : aux_sym_3620.aux_sym_6058 Q := g
  have z : ∀ {α β : Type} {x : Matrix α β ℚ}, AuxNs4330 Q x → aux_sym_4628 0 Q x := fun h i j => aux_sym_10103 (h i j)
  have s : ∀ {H : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, aux_sym_4628 1 Q φ → ∀ i, aux_sym_4628 4 Q (aux_sym_6863 ρ (φ *ᵥ Pi.single i 1)) := fun h i => by
    rw [mulVec_single_one]
    exact (aux_decl_294 g aux_sym_10281 fun k => aux_sym_4865 g (aux_sym_4729.B.AuxNs643.smul (h.aux_sym_41 k i) ((z (h_step_24769 k)).mono (l := 1)).aux_sym_41)).mono
  have aux_sym_1112 : aux_sym_3620.Le 1 Q (m * m) := .mul (.aux_decl_256 mQ) (.aux_decl_256 mQ)
  have aux_sym_9071 : m * m ≤ aux_sym_3620.E 4 Q := aux_sym_3620.up (aux_sym_3620.aux_sym_10407 g aux_sym_1112.mono)
  have aux_sym_6438 : aux_sym_4628 4 Q a := (z aux_sym_6198).mono
  have e : aux_sym_4881 ρ a (φ * φ') = Set.range fun o : Option (Fin H'.n) => o.elim a fun i => aux_sym_6863 ρ ((φ * φ') *ᵥ Pi.single i 1) := by
    rw [Option.range_eq]; rfl
  rw [← aux_sym_3620.aux_eq_lem_9873 18 4]
  refine submodule_le_of_coeff_lem (g.E 4) aux_sym_9071 lin F hS (Set.forall_mem_insert.2 ⟨aux_sym_6438, Set.forall_mem_range.2 fun k => (z (h_step_24769 k)).mono (l := 4)⟩)
    (Set.forall_mem_insert.2 ⟨aux_sym_6438, Set.forall_mem_range.2 (s (z h_step_47868).mono)⟩) ?_ ((z aux_sym_3644).mono (l := 4)) fun i j k =>
      aux_sym_3620.aux_sym_8093 4 (aux_sym_10103 ((h_step_35557 i j).2 k)).2
  rw [e]
  exact fun x => aux_lem_2913 (g.E 4) aux_sym_9071 lin (aux_sym_3620.up (aux_sym_3620.aux_sym_10407 g (aux_sym_3620.Le.mono (j := 2) (.mul (by
    rw [Fintype.card_option, Fintype.card_fin]; exact .add (.aux_decl_256 hQ') .aux_sym_373) aux_sym_1112))))
    (by exact Option.forall.2 ⟨aux_sym_6438, s (aux_lem_237 g ((Fintype.card_fin _).trans_le hQ) (z h_step_47868) (z h_step_2487))⟩)
end

set_option maxHeartbeats 1000000 in
theorem aux_lem_32038 (lin : matrixCardDef_3) (pos : auxDef_2938) (ld : auxDef_8314) : auxDef_3924 := by
  rintro D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ n Q g₀ h_step_46465 mQ aux_sym_10281 h_step_24769 aux_sym_6198 h_step_47868 h_step_2487 d₀ σ₀ cut σ₁ aux_sym_2758 hc ⟨U, aux_sym_3644, Ψ, h_step_35557, hΨ⟩
  have p₀ := d₀.pair.1
  have U₀ := (aux_sym_8738 σ₀).comp (aux_sym_8738 σ₁)
  obtain ⟨y₁, -, hy₁⟩ := σ₁.aux_sym_4418.superset ⟨cut.aux_sym_10990.2.2.2, (cut.inv j).2.2.2⟩
  obtain ⟨⟨_, f⟩, hS, iso, fa⟩ := aux_sym_10730 d₀ (pos _ _ _ _ _ _ _ _ _ d₀) (aux_sym_8738 σ₀) (σ₀.aux_sym_4418.subset ⟨y', cut.aux_sym_10990.2.2.2, rfl⟩).1 hc U
  replace f := aux_lem_6832 (y := y₀) f hΨ
  have h0 : H₀.n ≤ Q := σ₀.hom.2.1.ge.trans ((rank_le_height φ₀).trans aux_sym_10281)
  obtain ⟨c, aux_sym_9789, c0, core⟩ := aux_lem_5564 lin g₀ mQ aux_sym_10281 h0 (σ₁.hom.2.1.ge.trans ((rank_le_height φ₁).trans h0)) h_step_24769 aux_sym_6198 h_step_47868 h_step_2487 aux_sym_3644 h_step_35557 f hS
  obtain ⟨_, _, ld⟩ := ld H₀ (s₀ j) H₁ φ₁ c₁ cut.aux_sym_10990.1 (cut.inv j).1 (cut.inv j).2.1 σ₁ n
  obtain ⟨aux_sym_572, h_step_25513, hda, h_step_53046⟩ : ∃ aux_sym_572 : ℕ, 0 < aux_sym_572 ∧ (∀ i : Fin m₀ × Fin m₀, ∃ z : ℤ, aux_sym_572 • a₀ i.1 i.2 = z) ∧ aux_sym_572 = Q.factorial :=
    ⟨_, Q.factorial_pos, fun i => aux_lem_10720 (aux_sym_10103 (aux_sym_6198 _ _)).2, rfl⟩
  have aux_sym_5273 := f.le.2.1
  have aux_sym_2158 : e₀ i ∈ Subalgebra.centralizer ℚ (aux_sym_4881 ρ₀ a₀ (φ₀ * φ₁)) := Set.forall_mem_insert.2 ⟨(p₀.inv i).2.2.2.2.2.1,
    Set.forall_mem_range.2 fun k => ((p₀.inv i).2.2.2.2.2.2 _).1 (by rw [mulVec_mulVec, ← Matrix.mul_assoc, aux_eq_lem_11312 σ₀])⟩
  refine ⟨(c.factorial + aux_sym_572 + 2 * (m₀ * n) + 2 + 2) * (n + 9) * 2 * c * 13, h_step_53046 ▸ aux_le_lem_6305 g₀ aux_sym_9789 h_step_46465 mQ, ?_⟩
  clear g₀ aux_sym_9789 h_step_53046
  rintro D ι X t m ρ ψ a z e q₁ α l e' H φ ι' s l' hn aux_sym_10091 ex R ⟨aux_sym_6518, hκ, hm⟩ ⟨h_step_24263, h_step_50890, -⟩ hl ⟨A, aux_sym_966, eA⟩ de σ h_step_7180 hφ h_step_42661 ex' ⟨β, h_step_11483, hβ⟩
  have p := R.pair.1
  have sk := aux_sym_5146 p
  obtain ⟨H', φ', ι'', σ', -, hφ', h_step_45195, -⟩ := ld H ι' X (s j) X β l' σ.hom.1 (σ.hom.2.1.ge.trans ((rank_le_height φ).trans hn)) h_step_42661
    (fun _ => ex' j) h_step_11483 hβ
  have U' := (aux_sym_8738 σ).comp (aux_sym_8738 σ')
  obtain ⟨h, aux_sym_6347, A', aux_sym_2864, hh, aux_sym_10311⟩ := aux_decl_159 p (aux_sym_8738 σ) _ h_step_11483.2.1
  have aux_sym_8911 := aux_lem_264 aux_sym_2864 aux_sym_966
  have aux_sym_801 : A * up ℝ (e i) * aux_sym_92 ψ A = up ℝ e' := (congrArg (· * _) eA.symm).trans (by rw [mul_assoc, (aux_eq_lem_16116 p aux_sym_966).2.1, mul_one]; rfl)
  have cr := aux_sym_801 ▸ aux_sym_1002 p h_step_24263 hl aux_sym_966
  have aux_sym_2723 : A' * A * up ℝ (e i) * aux_sym_92 ψ (A' * A) = up ℝ e' := by
    rw [sk.mul, mul_assoc A', mul_assoc A', ← mul_assoc _ (aux_sym_92 ψ A), aux_sym_801, ← mul_assoc,
      ← (aux_sym_10311 _ fun v => (cr _).1 (by rw [mulVec_mulVec, ← aux_eq_lem_15563, aux_eq_lem_11312 σ])).eq, mul_assoc, (aux_eq_lem_16116 p aux_sym_2864).2.1, mul_one]
  generalize A' * A = P at aux_sym_8911 aux_sym_2723
  obtain ⟨aux_sym_918, aux_sym_3199, aux_sym_7320⟩ := aux_eq_lem_16116 p aux_sym_8911
  obtain ⟨κ, aux_sym_5653, aux_sym_4640⟩ : ∃ κ : aux_sym_5046 m₀ ℚ →ₗ[ℚ] aux_sym_5046 m ℚ, (∀ x, Commute a (κ x)) ∧ ∀ {x} (r : x ∈ B a₀), κ x = aux_sym_6518 ⟨x, hS.le r⟩ := by
    obtain ⟨pr, r⟩ := (Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀))).val.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact ⟨aux_sym_6518.toLinearMap ∘ₗ pr, fun x => (hκ _).1.symm, fun k => congrArg aux_sym_6518 (LinearMap.congr_fun r ⟨_, hS.le k⟩)⟩
  have aux_sym_5336 : κ 1 = 1 := (aux_sym_4640 (one_mem _)).trans (map_one aux_sym_6518)
  have km : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → κ (x * y) = κ x * κ y := fun r s => by rw [aux_sym_4640 r, aux_sym_4640 s, aux_sym_4640 (mul_mem r s), ← map_mul]; rfl
  have aux_sym_1211 : ∀ {x}, x ∈ B a₀ → κ (aux_sym_92 h_step_36782 x) = aux_sym_92 ψ (κ x) := fun r => by
    rw [aux_sym_4640 r, aux_sym_4640 (f.fx.sk.aux_sym_1126 f.fx.as r)]
    exact (sk.iff.2 ((hκ _).2.2.2.2.1 _ (f.fx.sk.iff.1 rfl))).symm
  have h_step_42327 : ∀ v, κ (aux_sym_6863 ρ₀ v) = aux_sym_6863 ρ (ι *ᵥ v) := LinearMap.congr_fun (f := κ ∘ₗ aux_sym_6863 ρ₀) (g := aux_sym_6863 ρ ∘ₗ ι.mulVecLin)
    ((Pi.basisFun ℚ _).ext fun k => by
      simpa only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one] using!
        (aux_sym_4640 (aux_sym_9753 p₀ _)).trans ((hκ _).2.2.1 k (aux_eq_lem_8227 k)))
  have aux_sym_2081 : a₀ ∈ B a₀ := Commute.refl a₀
  obtain ⟨θ, hθ⟩ : ∃ θ : aux_sym_5046 m₀ ℚ → aux_sym_5046 m ℝ, ∀ x, P * up ℝ (κ x) * aux_sym_92 ψ P = θ x := ⟨_, fun _ => rfl⟩
  have h_step_38244 : ∀ v, θ (aux_sym_6863 ρ₀ v) = aux_sym_3178 ρ (h *ᵥ aux_sym_4062 (α * ι) *ᵥ aux_sym_8218 v) := fun v => by
    rw [← hθ, h_step_42327, aux_lem_31049, aux_sym_7320, aux_eq_lem_15563, ← eq_of_matrix_lem_481, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
  have h_step_23852 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → θ (x * y) = θ x * θ y := fun r s => by
    simp only [← hθ, km r s, map_mul, mul_assoc]; rw [← mul_assoc _ P, aux_sym_918, one_mul]
  have h_step_10021 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → Commute x y → Commute (θ x) (θ y) := fun r s k =>
    (h_step_23852 r s).symm.trans ((congrArg θ k).trans (h_step_23852 s r))
  have da' : aux_sym_92 ψ (up ℝ a) = -up ℝ a := by rw [aux_eq_lem_3455, aux_eq_lem_13211 p, map_neg]
  have aux_sym_7430 : Commute (up ℝ a) P := aux_sym_8911.2.1.symm
  have h_step_43632 : ∀ x, Commute (up ℝ a) (θ x) := fun x => hθ x ▸ (aux_sym_7430.mul_right ((aux_sym_5653 x).map (up ℝ))).mul_right (sk.aux_sym_1126 da' aux_sym_7430)
  have h_step_36460 : ∀ {x}, x ∈ B a₀ → aux_sym_92 h_step_36782 x = x → aux_sym_92 ψ (θ x) = θ x := fun r s => by
    rw [← hθ, sk.mul, sk.mul, sk.aux_sym_4684, aux_eq_lem_3455, ← aux_sym_1211 r, s, ← mul_assoc]
  have h_step_23773 : θ (e₀ i) = up ℝ e' := by rw [← hθ, aux_sym_4640 (aux_sym_5273 aux_sym_2158), (hκ _).2.2.2.1 i rfl, aux_sym_2723]
  have aux_sym_5940 : ∀ v, h *ᵥ aux_sym_4062 (α * ι) *ᵥ aux_sym_4062 φ₀ *ᵥ v = aux_sym_4062 φ *ᵥ aux_sym_4062 (β * ι') *ᵥ v := fun v => by
    rw [aux_sym_192 (show _ = aux_sym_4062 φ * aux_sym_4062 ι' by rw [← aux_eq_lem_15563, ← hφ, aux_eq_lem_15563]), aux_sym_192 hh, aux_eq_lem_15563, ← mulVec_mulVec]; rfl
  have h_step_17050 : ∀ v, h *ᵥ aux_sym_4062 (α * ι) *ᵥ aux_sym_4062 (φ₀ * φ₁) *ᵥ v = aux_sym_4062 (φ * φ') *ᵥ aux_sym_4062 ι'' *ᵥ v := fun v => by
    rw [aux_eq_lem_15563 φ₀, ← mulVec_mulVec, aux_sym_5940, aux_sym_192 (show aux_sym_4062 (β * ι') * _ = aux_sym_4062 φ' * aux_sym_4062 ι'' by rw [← aux_eq_lem_15563, ← hφ', aux_eq_lem_15563]), aux_eq_lem_15563, ← mulVec_mulVec]
  have aux_sym_2903 : ∀ {G G'} {W : Submodule ℝ (aux_sym_5046 m ℝ)}, Commute (up ℝ a) G → (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) →
      ∀ y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')), up ℝ a * up ℝ a * y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')) :=
    fun r k y s => by simpa only [Submodule.mem_comap, LinearMap.mulLeftRight_apply, ← mul_assoc, (r.mul_left r).eq] using k _ s
  have aux_sym_10948 : ∀ {x}, Commute (up ℝ a) x → ∀ y ∈ (aux_sym_5368 x).toSubmodule, up ℝ a * up ℝ a * y ∈ (aux_sym_5368 x).toSubmodule :=
    fun r y s => (r.symm.mul_right r.symm).mul_right s
  have aux_sym_7960 : ∀ W : Submodule ℝ (aux_sym_5046 m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (aux_sym_6863 ρ₀ x) ∈ W) → ∀ v, aux_sym_3178 ρ v ∈ W := fun W k r v => by
    have := mem_of_matrix_submodule_lem_5 p (aux_sym_1800 R.cut.1) aux_sym_10091 (aux_sym_2903 (G' := aux_sym_92 ψ P) aux_sym_7430 k) (fun x => by
      simpa only [aux_eq_lem_4667, one_mulVec, ← hθ, h_step_42327, aux_lem_31049, eq_of_matrix_lem_481] using! r x) ((h * aux_sym_1372 α)⁻¹ *ᵥ v)
    rwa [Submodule.mem_comap, LinearMap.mulLeftRight_apply, aux_sym_7320, aux_eq_lem_4667, one_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (aux_sym_2952 (aux_mem_lem_2090 aux_sym_6347 h_step_50890)).1.1, one_mulVec] at this
  have aux_sym_5444 : ∀ W : Submodule ℝ (aux_sym_5046 m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (aux_sym_6863 ρ₀ ((φ₀ * φ₁) *ᵥ x)) ∈ W) →
      ∀ v, aux_sym_3178 ρ (aux_sym_4062 (φ * φ') *ᵥ v) ∈ W := fun W k r => mem_of_matrix_submodule_lem_5 p U' h_step_45195 k fun x => by simpa only [h_step_38244, ← eq_of_matrix_lem_481, h_step_17050] using r x
  obtain ⟨r1, aux_sym_8407, aux_sym_7014⟩ := aux_sym_9322 R.den.2.1
  obtain ⟨r2, aux_sym_6691, aux_sym_619⟩ := aux_sym_9322 R.den.2.2.1
  obtain ⟨aux_sym_1252, aux_sym_5404, aux_sym_2634⟩ := aux_sym_9322 de
  choose aux_sym_8663 aux_sym_9087 aux_sym_6603 using fun k => aux_sym_9322 (R.den.1 k)
  obtain ⟨aux_sym_1726, aux_sym_7089, h_step_14060⟩ := aux_sym_9322 ((hκ ⟨_, hS.le (nsmul_mem aux_sym_2081 aux_sym_572)⟩).2.1 ⟨1, one_pos, le_rfl, fun i j => (hda (i, j)).elim fun w r =>
    (congrArg Rat.den r).dvd⟩)
  obtain ⟨aux_sym_9842, aux_sym_4226, h_step_36088⟩ := aux_sym_9322 aux_sym_10091.1
  obtain ⟨aux_sym_6830, aux_sym_3940, h_step_43116⟩ := aux_sym_9322 (aux_lem_296 h_step_7180 (aux_lem_296 h_step_11483.2.2 h_step_42661.1))
  have aux_sym_6281 : m ≤ m₀ * n := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => d₀.cut.aux_sym_10990.1.1 (funext fun i =>
    (Fin.cast z i).elim0))).trans (hm.trans_le (Nat.mul_le_mul_left _ hn))
  have h_step_40029 : 0 < (aux_sym_9261 D.L ℤ).det.natAbs ∧ (aux_sym_9261 D.L ℤ).det.natAbs ≤ X := ⟨Int.natAbs_pos.2 fun z => det_ne_zero_lem_7 (R := ℚ) D.mem (by
    rw [aux_sym_5119, ← Int.cast_det, z, Int.cast_zero]), by have := R.cut.2.2.1; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
  obtain ⟨q, q0, aux_sym_1323, aux_sym_3308⟩ := aux_le_lem_1678 hn aux_sym_6281 c.factorial_pos h_step_25513 aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_4226 aux_sym_3940 h_step_40029
  have aux_sym_1403 : ∀ {x : aux_sym_5046 m ℝ} {r k}, k ≠ 0 → r • x ∈ Λ m → r ^ k • x ∈ Λ m := fun {x r k} aux_sym_5270 w => by
    simpa only [smul_smul, ← pow_succ, Nat.sub_one_add_one aux_sym_5270] using nsmul_mem w (r ^ (k - 1))
  have dq := fun k => aux_sym_10578 (aux_sym_6603 k q (aux_sym_3308 (.inl k)))
  have aux_sym_4711 : ∀ x ∈ Λ m, q ^ 2 • aux_sym_92 ψ x ∈ Λ m := fun x w => by
    simpa only [aux_sym_7060, smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (aux_sym_10578 (aux_sym_619 q (aux_sym_3308 (.inr 1)))) (lam w).2.2.1) (aux_sym_10578 (aux_sym_7014 q (aux_sym_3308 (.inr 0))))
  have dA : q ^ 2 • up ℝ (κ a₀) ∈ Λ m := aux_sym_1403 two_ne_zero (by
    obtain ⟨w, r⟩ : aux_sym_572 * aux_sym_1726 ∣ q := aux_sym_3308 (.inr 3)
    have := aux_sym_10578 (h_step_14060 _ (dvd_mul_right aux_sym_1726 w))
    rwa [← aux_sym_4640 (nsmul_mem aux_sym_2081 aux_sym_572), map_nsmul, map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← r] at this)
  have lq : 2 * X + 2 * m + 1 ≤ q := Nat.le_of_dvd q0 (aux_sym_3308 (.inr 7))
  have aux_sym_1247 := Nat.le_self_pow two_ne_zero q
  obtain ⟨h_step_24564, core⟩ := core m ψ a κ P (q ^ 2) θ ⟨⟨sk, aux_eq_lem_13211 p, R.pair.2.1⟩, aux_sym_5336, km, aux_sym_1211, aux_sym_5653, fun x r w => aux_mem_lem_1234 R.aux_sym_947 r.symm
    (aux_sym_7960 _ (aux_sym_10948 r) fun v => hθ _ ▸ (w _ (aux_sym_9753 p₀ v)).symm), fun x r => aux_sym_4696 p.cm.2.2.2.1 (R.aux_sym_947 x (Commute.of_map aux_injective_lem_345 (aux_sym_6257 rfl r).symm)
      fun k => Commute.of_map aux_injective_lem_345 (aux_sym_6257 (Commute.map (p.lie k k).2.2.symm (up ℝ)) r).symm), ⟨aux_sym_918, aux_sym_7430⟩, pow_pos q0 2, by omega, aux_sym_4711,
    Set.forall_mem_insert.2 ⟨dA, Set.forall_mem_range.2 fun k => by rw [← aux_eq_lem_8227 (ρ := ρ₀), h_step_42327]; exact aux_sym_3459 dq (h_step_36088 q (aux_sym_3308 (.inr 4))) k⟩,
    Set.forall_mem_insert.2 ⟨by
      rwa [(Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) (c := up ℝ (κ a₀)) (by
        simpa [← AlgHom.map_adjoin_singleton] using ⟨_, aux_sym_4640 aux_sym_2081 ▸ ((hκ _).2.2.2.2.2 rfl).1, rfl⟩) aux_sym_7430.symm).eq, mul_assoc, aux_sym_3199, mul_one],
      Set.forall_mem_range.2 fun k => by
        rw [hθ, h_step_38244, ← eq_of_matrix_lem_481, aux_sym_5940, eq_of_matrix_lem_481, eq_of_matrix_lem_481, mulVec_mulVec, ← aux_lem_31049]; exact aux_sym_3459 dq (h_step_43116 q (aux_sym_3308 (.inr 5))) k⟩⟩
    ((aux_sym_3308 (.inr 8)).pow two_ne_zero) hθ
  have aux_sym_2187 := Nat.le_self_pow c0.ne' (q ^ 2)
  refine ⟨((q ^ 2) ^ c) ^ 13, pow_pos (pow_pos (pow_pos q0 2) c) 13, ?_, ?_⟩
  · rw [pow_mul, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left aux_sym_1323 2) c) 13
  replace aux_sym_4711 := fun x w => aux_sym_1403 c0.ne' (aux_sym_4711 x w)
  replace dq := fun k => aux_sym_1403 c0.ne' (aux_sym_1403 two_ne_zero (dq k))
  have aux_sym_6275 := aux_sym_1403 c0.ne' (aux_sym_1403 two_ne_zero (aux_sym_10578 (aux_sym_2634 q (aux_sym_3308 (.inr 2)))))
  have aux_sym_6987 : (aux_sym_9261 D.L ℤ).det ∣ ((q ^ 2) ^ c : ℕ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((aux_sym_3308 (.inr 6)).pow two_ne_zero).pow c0.ne'))
  generalize (q ^ 2) ^ c = Q at *
  obtain ⟨e1, e2, aux_sym_5426⟩ := f.aux_sym_2758
  obtain ⟨F, hF⟩ : ∃ F, up ℝ F = θ e₁ := (lam h_step_24564).2.2.2.elim fun w r => ⟨(Q : ℚ)⁻¹ • w, by
    rw [map_smul, r, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]⟩
  have h_step_50578 : ∀ b ∈ Subalgebra.centralizer ℚ (aux_sym_4881 ρ₀ a₀ (φ₀ * φ₁)), ∀ v, Commute (θ b) (aux_sym_3178 ρ (aux_sym_4062 (φ * φ') *ᵥ v)) := fun b r =>
    aux_sym_5444 _ (aux_sym_10948 (h_step_43632 b)) fun x => h_step_10021 (aux_sym_5273 r) (aux_sym_9753 p₀ _) (aux_sym_5202 r x)
  have nz : aux_sym_3178 ρ (aux_sym_4062 (φ * φ') *ᵥ aux_sym_8218 (ι'' *ᵥ 1)) * up ℝ F ≠ 0 := fun r => σ₁.hom.1.1 (funext fun k => by
    haveI : Nontrivial (aux_sym_5046 m ℚ) := ⟨⟨_, _, R.pair.2.1⟩⟩
    rw [← eq_of_matrix_lem_481, ← h_step_17050, eq_of_matrix_lem_481, ← h_step_38244, hF, ← h_step_23852 (aux_sym_9753 p₀ _) (aux_sym_5273 aux_sym_5426), ← hθ, (IsUnit.of_mul_eq_one _ aux_sym_918).mul_left_eq_zero,
      (IsUnit.of_mul_eq_one _ aux_sym_3199).mul_right_eq_zero, map_eq_zero_iff _ aux_injective_lem_345] at r
    exact (one_ne_zero (congrFun (fa _ (eq_zero_of_linear_map_lem_8 f.fx aux_sym_5336 km (mul_mem (aux_sym_9753 p₀ _) (aux_sym_5273 aux_sym_5426)) r)) k)).elim)
  have aux_sym_5853 := hF ▸ aux_sym_8240 p U' (hF ▸ h_step_50578 _ aux_sym_5426) nz
  have inj : Function.Injective (aux_sym_3178 ρ) := (injective_iff_map_eq_zero _).2 fun v r => aux_sym_8240 p (aux_sym_1800 R.cut.1) (f := 1)
    (fun _ => by simp) (x := (φ * φ') *ᵥ ι'' *ᵥ 1) (by simpa only [aux_eq_lem_4667, one_mulVec, map_one, mul_one, eq_of_matrix_lem_481] using left_ne_zero_of_mul nz)
    v (by simp [aux_eq_lem_4667, r])
  have aux_sym_3138 : h *ᵥ aux_sym_4062 (α * ι) *ᵥ (aux_sym_4062 φ₀ *ᵥ c₁ + c₀) = aux_sym_4062 φ *ᵥ aux_sym_816 (β * ι') c₁ + aux_sym_816 (α * ι) c₀ := by
    rw [mulVec_add, mulVec_add, aux_sym_5940]
    refine congrArg _ (inj ?_)
    rw [← (aux_eq_lem_16116 p aux_sym_2864).2.2, ← show _ = A' * aux_sym_3178 ρ (aux_sym_4062 _ *ᵥ _) from aux_sym_10311 _ (aux_lem_25222 p (aux_sym_8738 σ)), mul_assoc, (aux_eq_lem_16116 p aux_sym_2864).2.1, mul_one]; rfl
  have aux_sym_752 : ∀ {S v y}, (∀ b ∈ S, Commute (up ℝ b) (aux_sym_3178 ρ₀ v)) → (∀ x, (∀ b ∈ S, Commute b (aux_sym_6863 ρ₀ x)) → Commute y (θ (aux_sym_6863 ρ₀ x))) →
      Commute y (aux_sym_3178 ρ (h *ᵥ aux_sym_4062 (α * ι) *ᵥ v)) := fun r k => mem_of_submodule_lem_127 r (W := (aux_sym_5368 _).toSubmodule.comap
    (aux_sym_3178 ρ ∘ₗ h.mulVecLin ∘ₗ (aux_sym_4062 (α * ι)).mulVecLin)) fun x w => (h_step_38244 x ▸ k x w :)
  have hA : (fun x => aux_sym_816 φ x + aux_sym_816 (α * ι) c₀) '' W.aux_sym_4831 H (aux_sym_1372 l') = (aux_sym_4062 (φ * φ') *ᵥ · + (aux_sym_4062 φ *ᵥ aux_sym_816 (β * ι') c₁ + aux_sym_816 (α * ι) c₀)) '' H'.X := by
    rw [← σ'.aux_sym_4418, Set.image_image]
    exact Set.image_congr fun x _ => by rw [aux_eq_lem_15563, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl
  have fx := hA.superset.trans ((Set.image_mono (Set.sep_subset _ _)).trans σ.aux_sym_4418.subset)
  rw [hA]
  generalize aux_sym_4062 φ *ᵥ aux_sym_816 (β * ι') c₁ + aux_sym_816 (α * ι) c₀ = c' at *
  have aux_sym_1681 : ∀ b ∈ Subalgebra.centralizer ℚ (aux_sym_4881 ρ₀ a₀ (φ₀ * φ₁)), e₁ * b * e₁ = b → ∀ w, Commute (aux_sym_3313 ρ z (aux_sym_4062 (φ * φ') *ᵥ w + c')) (θ b) :=
    fun b r k w => (aux_lem_18619 p (h_step_43632 b).symm (by
      have := aux_sym_752 (S := {b}) (by rintro _ rfl; exact iso _ r k) fun x w => h_step_10021 (aux_sym_5273 r) (aux_sym_9753 p₀ _) (w b rfl)
      rw [← hy₁, show aux_sym_4062 φ₀ *ᵥ _ + c₀ = aux_sym_4062 (φ₀ * φ₁) *ᵥ y₁ + (aux_sym_4062 φ₀ *ᵥ c₁ + c₀) by
        rw [aux_eq_lem_15563, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl, mulVec_add, mulVec_add, h_step_17050, aux_sym_3138] at this
      simpa only [← map_add, mulVec_sub, ← add_assoc, sub_add_cancel] using! (h_step_50578 b r (w - aux_sym_4062 ι'' *ᵥ y₁)).add_right this)).symm
  rintro N g₀ _ aux_sym_3759 rfl _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ cg g1 g2 aux_sym_8244
  choose w hw using cg
  have eg : up ℝ (aux_sym_7836.aux_sym_3395 g₀) = 1 + (Q ^ 13 * N) • (Int.castRingHom ℝ).mapMatrix (of w) := by
    rw [← map_nsmul, ← map_one (Int.castRingHom ℝ).mapMatrix, ← map_add, ← sub_eq_iff_eq_add'.1 (Matrix.ext fun i j =>
      (hw i j).trans (nsmul_eq_mul _ _).symm : g₀ - 1 = (Q ^ 13 * N) • of w)]
    exact Matrix.ext fun _ _ => Rat.cast_intCast _
  have h_step_44135 : (Int.castRingHom ℝ).mapMatrix (of w) ∈ Λ m := ⟨_, rfl⟩
  replace g1 := sk.aux_sym_3790.1 (show (up ℝ (aux_sym_7836.aux_sym_3395 g₀))ᵀ * _ * _ = _ by simpa only [map_mul, aux_eq_lem_12487] using congrArg (up ℝ) g1)
  replace g2 := congrArg (up ℝ) g2
  rw [map_mul, map_sub, map_one] at g2
  change up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _ at aux_sym_8244
  change ∃ γ ∈ _, _ ∧ _ ∧ _ ∧ ∀ y, aux_sym_4062 l *ᵥ y = y → up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _
  generalize up ℝ (aux_sym_7836.aux_sym_3395 g₀) = g, (Int.castRingHom ℝ).mapMatrix (of w) = w, up ℝ e' = E at *
  subst h_step_23773
  have aux_sym_6886 := aux_sym_6886 p (aux_lem_12690 p R.cut.2.1 R.pair.2.2 (fx ⟨x, hx, rfl⟩).1)
  have d0 := f.fx.sk.iff.2 (p₀.inv i).2.2.2.2.1
  have aux_sym_10280 := (h_step_23852 (aux_sym_5273 aux_sym_2158) (aux_sym_5273 aux_sym_2158)).symm.trans (congrArg θ (p₀.inv i).2.2.2.1)
  have E2 := h_step_36460 (aux_sym_5273 aux_sym_2158) d0
  have aux_sym_5369 := (h_step_23852 (aux_sym_5273 aux_sym_5426) (aux_sym_5273 aux_sym_5426)).symm.trans (congrArg θ e1)
  have aux_sym_4354 := h_step_36460 (aux_sym_5273 aux_sym_5426) e2
  have aux_sym_8988 := (h_step_23852 (aux_sym_5273 aux_sym_5426) (aux_sym_5273 aux_sym_2158)).symm.trans (congrArg θ aux_sym_2758)
  have aux_sym_4970 : θ (e₀ i) * θ e₁ = θ e₁ := by simpa only [sk.mul, E2, aux_sym_4354] using congrArg (aux_sym_92 ψ) aux_sym_8988
  have h_step_27324 : ∀ {y}, y ∈ H'.X → Commute (aux_sym_3313 ρ z (aux_sym_4062 (φ * φ') *ᵥ y + c')) (θ (e₀ i)) := fun r =>
    (aux_lem_18619 p (h_step_43632 _).symm ((cr _).1 (fx ⟨_, r, rfl⟩).2)).symm
  have aux_sym_2264 : ∀ y, Commute (aux_sym_3313 ρ z y) (up ℝ a) := fun y => (aux_lem_18619 p (Commute.refl _) (aux_lem_7826 p y).symm).symm
  have aux_sym_9936 := aux_sym_1681 _ aux_sym_5426 (by rw [e1, e1])
  have aux_sym_10862 := aux_sym_9628 sk g1 g2 E2 (h_step_27324 hx) aux_sym_8244 aux_sym_8988 aux_sym_4970 (aux_sym_9936 x') aux_sym_6886 (aux_sym_9936 x) aux_sym_3759 aux_sym_4711 eg h_step_44135 h_step_24564 (by
    have l := aux_le_lem_2439 sk aux_sym_6886 aux_sym_5369 aux_sym_4354 (.one_right _) (aux_sym_9936 x) (.one_left _)
    simp only [one_mul, sk.aux_sym_62, trace_one, Fintype.card_fin] at l
    exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast (by omega : 2 * m < Q)))
  have ga := aux_sym_9628 sk g1 g2 E2 (h_step_27324 hx) aux_sym_8244 (k := up ℝ a * θ (e₀ i)) (by rw [mul_assoc, aux_sym_10280]) (by rw [← mul_assoc, ← (h_step_43632 _).eq, mul_assoc, aux_sym_10280])
    ((aux_sym_2264 _).mul_right (h_step_27324 hx')) aux_sym_6886 ((aux_sym_2264 _).mul_right (h_step_27324 hx)) aux_sym_3759 aux_sym_4711 eg h_step_44135 (by
      obtain ⟨r, k, w⟩ := aux_sym_9322 R.den.2.2.2.1
      simpa only [one_smul, mul_smul_comm] using mul_mem (aux_sym_10578 (w 1 (le_antisymm k.2 k.1).dvd)) aux_sym_6275) (by
      have l := aux_le_lem_2439 sk aux_sym_6886 aux_sym_10280 E2 (aux_sym_2264 _) (h_step_27324 hx) (h_step_43632 _)
      rw [da', neg_mul, ← map_mul, trace_neg, trace_alg_hom_eq_lem, ← map_neg] at l
      exact (mul_le_mul_of_nonneg_left (l.trans (Rat.cast_le.2 R.den.2.2.2.2.1)) two_pos.le).trans_lt
        (by exact_mod_cast (by omega : 2 * X < Q)))
  have aux_sym_7481 : Commute (up ℝ a) w := aux_eq_lem_12967 (mul_pos (pow_pos (by omega : 0 < Q) 13) aux_sym_3759) (by
    have : up ℝ a * g = g * up ℝ a := by
      linear_combination (norm := noncomm_ring) ga.eq + up ℝ a * g2 + up ℝ a * aux_sym_3303 sk g1 g2 E2 - g2 * up ℝ a + (g - 1) * (h_step_43632 (e₀ i)).eq
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using this)
  have h_step_24144 : aux_sym_92 ψ g * θ e₁ = θ e₁ * aux_sym_92 ψ g := by simpa only [sk.mul, aux_sym_4354] using congrArg (aux_sym_92 ψ) aux_sym_10862.eq
  have aux_sym_10206 : aux_sym_92 ψ (1 - θ e₁ + g * θ e₁) = 1 - θ e₁ + θ e₁ * aux_sym_92 ψ g := by rw [map_add, map_sub, sk.aux_sym_62, sk.mul, aux_sym_4354]
  obtain ⟨G, v, aux_sym_6589, h_step_37178, aux_sym_10825, aG, G2, aux_sym_8878, aux_sym_2249⟩ := core (Q ^ 4 * N) _ (1 - θ e₁ + g * θ e₁) (w * Q • θ e₁) aux_sym_6886 (aux_sym_2264 _).symm
    (mul_pos (pow_pos (by omega) 4) aux_sym_3759) (by
      simp only [eg, add_mul, one_mul, smul_mul_assoc, mul_smul_comm]; module) (mul_mem h_step_44135 h_step_24564) (aux_sym_7481.mul_right ((h_step_43632 _).smul_right Q)) (by
      rw [aux_sym_10206]
      linear_combination (norm := noncomm_ring) aux_sym_5369 + aux_sym_5369 - aux_sym_10862.eq * θ e₁ - g * aux_sym_5369 - θ e₁ * h_step_24144 - aux_sym_5369 * aux_sym_92 ψ g + θ e₁ * g1 * θ e₁)
    (by linear_combination (norm := noncomm_ring) aux_sym_5369 - g * aux_sym_5369) fun b r k => ⟨aux_sym_1681 b r k x, by
      have u1 : θ e₁ * θ b = θ b := (h_step_23852 (aux_sym_5273 aux_sym_5426) (aux_sym_5273 r)).symm.trans (congrArg θ (by rw [← k, ← mul_assoc, ← mul_assoc, e1]))
      have aux_sym_8753 : θ b * θ e₁ = θ b := (h_step_23852 (aux_sym_5273 r) (aux_sym_5273 aux_sym_5426)).symm.trans (congrArg θ (by rw [← k, mul_assoc, e1]))
      rw [aux_sym_10206, ← h_step_24144, ← aux_sym_10862.eq, add_mul, sub_mul, one_mul, mul_assoc _ _ (θ b), u1, sub_self, zero_add, mul_assoc, mul_add, mul_sub,
        ← mul_assoc _ _ g, aux_sym_8753, mul_one, sub_self, zero_add, ← mul_assoc]
      exact aux_sym_7980 sk g1 g2 E2 (h_step_27324 hx) aux_sym_8244 (by rw [← aux_sym_8753, mul_assoc, aux_sym_8988]) (by rw [← u1, ← mul_assoc, aux_sym_4970]) (aux_sym_1681 b r k x')⟩
  have aux_sym_6612 := aux_sym_4391 p (aux_sym_1800 R.cut.1)
  simp only [aux_eq_lem_4667, mulVecLin_one, LinearMap.comp_id] at aux_sym_6612
  obtain rfl : l = α * t i * α⁻¹ := by rw [← hl, mul_assoc, aux_decl_695 h_step_24263, mul_one]
  refine (aux_decl_348 p U' inj aux_sym_3759 (by omega) dq aux_sym_6987 aux_sym_4711 (aux_eq_lem_6556 (aux_lem_28435 (aux_lem_28435 h_step_24263 (p.inv i).1) (aux_lem_29732 h_step_24263)).2.2) (by
    rw [← aux_eq_lem_15563, ← mul_assoc, ← mul_assoc, hl, mul_assoc α, (p.inv i).2.1, mul_one, aux_decl_695 h_step_24263, aux_eq_lem_4667]) cr (h_step_43632 _).symm aux_sym_10280 E2 aux_sym_6275 aux_sym_4970 aux_sym_5853
    ⟨hx, fx ⟨_, hx, rfl⟩⟩ ⟨hx', fx ⟨_, hx', rfl⟩⟩ aux_sym_6886 (aux_sym_9936 x) eg h_step_44135 g1 g2 aux_sym_8244 aux_sym_10862 h_step_37178 aux_sym_6589 aux_sym_10825 aG (by
      linear_combination (norm := noncomm_ring) G2 + (g - 1) * aux_sym_5369) (aux_sym_8878 _ aux_sym_5426) (aux_sym_8878 _ aux_sym_2158) (aux_sym_3138 ▸ aux_sym_752 (S := aux_sym_4881 ρ₀ a₀ (φ₀ * φ₁))
      (Set.forall_mem_insert.2 ⟨(aux_lem_7826 p₀ _).symm, Set.forall_mem_range.2 fun k => by rw [aux_lem_31049, ← eq_of_matrix_lem_481]; exact (aux_lem_25222 p₀ U₀ _).symm⟩)
      fun x r => (aux_sym_8878 _ r).symm) (aux_sym_7960 _ (aux_sym_2903 aG aux_sym_6612) fun x => aux_sym_2249 0 _ aux_sym_6612 ?_ _ ⟨x, rfl⟩)
    (aux_sym_5444 _ (aux_sym_2903 aG (aux_sym_4391 p U')) fun x => aux_sym_2249 1 _ (aux_sym_4391 p U') ?_ _ ⟨x, rfl⟩)).imp fun γ r => ⟨r.1, aux_injective_lem_345 (K := ℝ) ?_, r.2.2⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (h_step_38244 x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨aux_sym_4062 ι'' *ᵥ aux_sym_8218 x, ((h_step_38244 _).trans (congrArg _ ((congrArg (h *ᵥ _ *ᵥ ·) (eq_of_matrix_lem_481 _ x).symm).trans (h_step_17050 _)))).symm⟩
  rw [map_mul, map_mul _ _ (aux_sym_3395 γ), show up ℝ (aux_sym_3395 γ) = aux_sym_7426 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact r.2.1

end aux_sym_6671.aux_sym_532
