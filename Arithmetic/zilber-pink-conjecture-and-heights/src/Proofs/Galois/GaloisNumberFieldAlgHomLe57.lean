module
public import Proofs.Galois.GaloisNumberFieldAlgHom36
public import Proofs.Galois.GaloisNumberFieldAlgHom38
public import Proofs.Galois.GaloisNumberFieldAlgHom45
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero10
import Proofs.Measure.MeasureIntegrableGalois3
import Proofs.NumberField.NumberFieldZmodFinset
import Proofs.Measure.MeasureNumberFieldFinset

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs6046
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_le_lem_331 (hR : aux_sym_9833.Field.AuxNs305.zmodDistExpDef L) : ∃ c : ℕ, ∀ (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503)
    (p₀ : aux_sym_360 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065)
    (C : AuxNs423 g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.AuxNs1035 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (aux_sym_6957 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.aux_sym_10933 k) sc.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
      (aux_sym_5531 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.M k) sc.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.finsetDef_81 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531))
          ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := dist_eq_zero_lem_11 hR
  exact ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF aux_sym_6957 aux_sym_5531 => dist_finset_le_lem_3 w G C hF G.aux_sym_7269 G.M aux_sym_6957 aux_sym_5531
    (fun j hj => G.aux_lem_26744 hj.le) (fun j hj => G.aux_eq_lem_1288 hj.le)
    (fun k hk => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).1)⟩

theorem dist_le_lem_109 (hR : aux_sym_9833.Field.AuxNs305.zmodDistExpDef L) : ∃ c : ℕ, ∀ (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503)
    (p₀ : aux_sym_360 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065)
    (C : AuxNs423 g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.AuxNs1035 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (aux_sym_6957 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.aux_sym_10933 k) sc.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
      (γ : auxDef_4947),
      (∀ k < G.n, aux_decl_574 γ (G.X k) = w.auxDef_6287 1 (G.X k) fun o => G.finsetDef_11 k * w.algHomDef_175 1 G.R o) →
      dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • (γ • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)))
          ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := dist_eq_zero_lem_11 hR
  refine ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF aux_sym_6957 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with aux_sym_1930 | hnpos
  · have h0 : G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957 = 0 := by simp [aux_sym_6969, aux_sym_1930, aux_sym_4518]
    rw [h0, aux_sym_9332]
    simp [aux_sym_1930]
  obtain ⟨γ₀, h_step_6868, -, -, -, h_step_12288⟩ := G.aux_le_lem_2707
  let ν : w.W.M.F → (w.aux_sym_195 p₀).T.toAuxStruct262.X := fun y => (w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • y)
  have h_step_39722 : ∀ (h : auxDef_4947) (y : w.W.M.F), ν (h • y) = (w.aux_sym_2198 p₀).aux_decl_812 h (ν y) := by
    intro h y
    show (w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • h • y) = (w.aux_sym_2198 p₀).aux_decl_812 h ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • y))
    rw [AuxStruct53.aux_eq_lem_22, ← AuxStruct53.eq_of_nnreal_lem_290]
    exact w.toAuxStruct6.aux_sym_3378 p₀ h (g.β.toNNReal • y)
  let x₀ := G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957
  let S₀ := aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 : ℕ × (L ≃ₐ[ℚ] L) =>
    (aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 h_step_11866.1) (G.small (G.aux_sym_6888 0) h_step_11866.1 o)
  let S₁ := aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 : ℕ × (L ≃ₐ[ℚ] L) =>
    (aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 h_step_11866.1) (G.small (G.aux_sym_6888 1) h_step_11866.1 o)
  let P₁ := aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 : ℕ × (L ≃ₐ[ℚ] L) =>
    (aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y (aux_decl_574 γ₀ (aux_decl_574 γ (G.X h_step_11866.1)))
  have h_step_473 : G.small (G.aux_sym_6888 0) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [aux_sym_6888]
  have h_step_11691 : γ₀ • x₀ = S₀ := by
    show γ₀ • aux_sym_4518 _ _ = _
    rw [eq_of_finset_lem_52]
    refine aux_eq_lem_11186 fun h_step_11866 h_step_36527 => ?_
    have hk' : h_step_11866.1 < G.n := Finset.mem_range.1 (Finset.mem_product.1 h_step_36527).1
    rw [(aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).eqv γ₀ (G.X h_step_11866.1) (G.aux_lem_17867 hk'), h_step_6868 h_step_11866.1 hk', h_step_473]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • aux_sym_4518 _ _ = _
    rw [eq_of_finset_lem_52, eq_of_finset_lem_52]
    refine aux_eq_lem_11186 fun h_step_11866 h_step_36527 => ?_
    have hu := G.aux_lem_17867 (Finset.mem_range.1 (Finset.mem_product.1 h_step_36527).1)
    rw [(aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).eqv γ (G.X h_step_11866.1) hu, (aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).eqv γ₀ _ (hu.aux_decl_574 γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← h_step_11691, h_step_39722 γ₀ (γ • x₀), h_step_39722 γ₀ x₀]
    exact (((w.aux_sym_2198 p₀).aux_lem_24831 γ₀).dist_eq _ _).symm
  have h_step_41736 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 : ℕ × (L ≃ₐ[ℚ] L) =>
        (aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 h_step_11866.1) (G.small (G.aux_sym_6888 c') h_step_11866.1 o)))
        (ν x₀) ≤ G.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → aux_sym_1797 → 𝓞 L := fun j =>
      if j = G.n then fun o => aux_sym_1850 (w.aux_decl_33 1) (G.R o) else G.small (G.aux_sym_6888 c') j
    have aux_sym_6589 : ∀ j < G.n, v j = G.small (G.aux_sym_6888 c') j := fun j hj => if_neg (by omega)
    have key := dist_finset_le_lem_3 w G C hF v G.aux_sym_10933 aux_sym_6957 aux_sym_6957
      (fun j hj => by rw [aux_sym_6589 j hj]; exact G.aux_lem_4717 hc' hj)
      (fun j hj => by rw [aux_sym_6589 j hj]; exact G.aux_eq_lem_9434 hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1
        (by rw [aux_sym_6589 k hk] at h2; exact h2))
    rwa [aux_eq_lem_11186 fun h_step_11866 h_step_36527 => by
      rw [aux_sym_6589 h_step_11866.1 (Finset.mem_range.1 (Finset.mem_product.1 h_step_36527).1)]] at key
  have h_step_47938 : ∀ y : w.W.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).aux_sym_181 = 0 := by
    rintro y (rfl | rfl) <;> rw [aux_sym_6440.aux_sym_1080, aux_sym_4539 _ _ fun h_step_11866 h_step_36527 => ?_, mul_zero]
    · exact (aux_sym_6957 _ _ _).aux_sym_181 w (((G.aux_lem_17867 (Finset.mem_range.1 (Finset.mem_product.1 h_step_36527).1)).aux_decl_574 γ).aux_decl_574 γ₀)
    · exact (aux_sym_6957 _ _ _).aux_sym_181 w (G.aux_lem_4717 (Or.inr rfl) (Finset.mem_range.1 (Finset.mem_product.1 h_step_36527).1))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.fld_2271.le
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by
    have := (w.aux_decl_33 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have h_step_14809 : ∀ k < G.n, aux_sym_297 (fun o => w.algHomDef_175 1 (aux_decl_574 γ₀ (w.auxDef_6287 1 (G.X k) fun o => G.finsetDef_11 k * w.algHomDef_175 1 G.R o)) o ≠
      G.small (w.algHomDef_175 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
    intro k hk
    refine (h_step_12288 k hk).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : (0 : ℝ) ≤ 2 * G.n := by positivity
    nlinarith
  have h_step_13830 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.aux_sym_195 p₀).dist_nnreal_eq_zero_lem (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    have h_step_46732 : ∀ y : w.W.M.F, y.aux_sym_181 = 0 → y.aux_sym_2728 = y := fun y hy => by
      unfold aux_sym_6440.aux_sym_2728
      rw [hy, neg_zero, aux_sym_6440.aux_eq_lem_6083]
    rw [h_step_46732 _ (h_step_47938 _ (Or.inl rfl)), h_step_46732 _ (h_step_47938 _ (Or.inr rfl)), aux_sym_10020.dist_eq_of_nnreal_lem, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (dist_finset_le_lem_11 w G C hF hnpos aux_sym_6957 γ γ₀ hγ h_step_14809) g.fld_2271.le)
  have h1 := h_step_41736 1 (Or.inr rfl)
  have h0 := h_step_41736 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.aux_sym_1729.le
  have h_step_8065 : 0 ≤ g.β := g.fld_2271.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he h_step_8065]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end aux_sym_9833.Field.AuxNs6046
