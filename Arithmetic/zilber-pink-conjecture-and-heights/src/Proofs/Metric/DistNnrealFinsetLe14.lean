module
public import Proofs.Finset.ExpLogNnreal12
public import Proofs.Measure.MeasurableMeasureZmod67
import Proofs.Measure.MeasureZmodDistEqZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs1641

theorem dist_le_lem_331 (hR : zmodDistExpDef) : ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (Lp : ℕ) (t : AuxStruct14 g Lp)
    (L : AuxNs1641) (G₀ e₀ ε₀ : ℝ), L.AuxNs1035 c sc g t G₀ e₀ ε₀ →
    ∀ (aux_sym_6957 : ∀ r k, w.AuxStruct96 sc.ω (L.aux_sym_10933 k) sc.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
      (aux_sym_5531 : ∀ r k, w.AuxStruct96 sc.ω (L.M k) sc.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • L.finsetDef_81 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_5531))
          ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)) ≤
        L.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := dist_eq_zero_lem_11 hR
  exact ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF aux_sym_6957 aux_sym_5531 => L.dist_finset_le_lem_3 w t hF L.aux_sym_7269 L.M aux_sym_6957 aux_sym_5531
    (fun j hj => L.aux_lem_26744 hj.le) (fun j hj => L.aux_eq_lem_1288 hj.le)
    (fun k hk => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).1)⟩

theorem dist_le_lem_109 (hR : zmodDistExpDef) : ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (Lp : ℕ) (t : AuxStruct14 g Lp)
    (L : AuxNs1641) (G₀ e₀ ε₀ : ℝ), L.AuxNs1035 c sc g t G₀ e₀ ε₀ →
    ∀ (aux_sym_6957 : ∀ r k, w.AuxStruct96 sc.ω (L.aux_sym_10933 k) sc.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀) (γ : auxDef_4947),
      (∀ k < L.n, aux_decl_574 γ (L.X k) = aux_sym_76 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 L.R ω) →
      dist ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • (γ • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)))
          ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)) ≤
        2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := dist_eq_zero_lem_11 hR
  refine ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF aux_sym_6957 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos L.n with aux_sym_1930 | hnpos
  · have h0 : L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957 = 0 := by simp [aux_sym_6969, aux_sym_1930, aux_sym_4518]
    rw [h0, aux_sym_9332]
    simp [aux_sym_1930]
  obtain ⟨γ₀, h_step_6868, -, -, -, h_step_12288⟩ := L.aux_le_lem_2707
  let ν : w.A.M.F → w.A.X L.q₀ := fun y => (w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • y)
  have h_step_39722 : ∀ (h : auxDef_4947) (y : w.A.M.F), ν (h • y) = h • ν y := by
    intro h y
    show (w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • h • y) = h • (w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • y)
    rw [(smul_comm h g.β.toNNReal y).symm]
    exact (w.A.aux_eq_lem_8588 L.q₀ h (g.β.toNNReal • y) 0 AuxNs423.o).1
  let x₀ := L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957
  let S₀ := aux_sym_4518 (Finset.range L.n) fun k => (aux_sym_6957 (L.n - k) k).Y (aux_sym_4713 (L.aux_sym_10933 k) (L.small (L.aux_sym_6888 0) k))
  let S₁ := aux_sym_4518 (Finset.range L.n) fun k => (aux_sym_6957 (L.n - k) k).Y (aux_sym_4713 (L.aux_sym_10933 k) (L.small (L.aux_sym_6888 1) k))
  let P₁ := aux_sym_4518 (Finset.range L.n) fun k => (aux_sym_6957 (L.n - k) k).Y (aux_decl_574 γ₀ (aux_decl_574 γ (L.X k)))
  have h_step_473 : L.small (L.aux_sym_6888 0) = L.small (fun _ => 0) := by
    congr 1
    funext ω
    simp [aux_sym_6888]
  have h_step_11691 : γ₀ • x₀ = S₀ := by
    show γ₀ • aux_sym_4518 _ _ = _
    rw [eq_of_finset_lem_52]
    refine aux_eq_lem_11186 _ fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [(aux_sym_6957 (L.n - k) k).eqv γ₀ (L.X k) (L.aux_lem_17867 hk'), h_step_6868 k hk', h_step_473]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • aux_sym_4518 _ _ = _
    rw [eq_of_finset_lem_52, eq_of_finset_lem_52]
    refine aux_eq_lem_11186 _ fun k hk => ?_
    have hu := L.aux_lem_17867 (Finset.mem_range.1 hk)
    rw [(aux_sym_6957 (L.n - k) k).eqv γ (L.X k) hu, (aux_sym_6957 (L.n - k) k).eqv γ₀ _ (hu.aux_decl_574 γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← h_step_11691, h_step_39722 γ₀ (γ • x₀), h_step_39722 γ₀ x₀, _root_.dist_smul]
  have h_step_41736 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (aux_sym_4518 (Finset.range L.n) fun k => (aux_sym_6957 (L.n - k) k).Y (aux_sym_4713 (L.aux_sym_10933 k) (L.small (L.aux_sym_6888 c') k))))
        (ν x₀) ≤ L.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → aux_sym_1797 → ℤ := fun j => if j = L.n then aux_sym_1850 L.R else L.small (L.aux_sym_6888 c') j
    have aux_sym_6589 : ∀ j < L.n, v j = L.small (L.aux_sym_6888 c') j := fun j hj => if_neg (by omega)
    have key := L.dist_finset_le_lem_3 w t hF v L.aux_sym_10933 aux_sym_6957 aux_sym_6957
      (fun j hj => by rw [aux_sym_6589 j hj]; exact L.aux_lem_4717 hc' hj)
      (fun j hj => by rw [aux_sym_6589 j hj]; exact L.aux_eq_lem_9434 hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1 (by rw [aux_sym_6589 k hk] at h2; exact h2))
    rwa [aux_eq_lem_11186 (Finset.range L.n) fun k hk => by rw [aux_sym_6589 k (Finset.mem_range.1 hk)]] at key
  have h_step_47938 : ∀ y : w.A.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).aux_sym_181 = 0 := by
    rintro y (rfl | rfl) <;> rw [aux_sym_6440.aux_sym_1080, aux_sym_4539 _ _ fun k hk => ?_, mul_zero]
    · exact (aux_sym_6957 (L.n - k) k).mean _ ((L.aux_lem_17867 (Finset.mem_range.1 hk)).aux_decl_574 γ |>.aux_decl_574 γ₀)
    · exact (aux_sym_6957 (L.n - k) k).mean _ (L.aux_lem_4717 (Or.inr rfl) (Finset.mem_range.1 hk))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.fld_2271.le
  have h_step_13830 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.A.pl L.q₀).dist_nnreal_eq_zero_lem (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    rw [aux_eq_lem_12444 (h_step_47938 _ (Or.inl rfl)), aux_eq_lem_12444 (h_step_47938 _ (Or.inr rfl)), aux_sym_10020.dist_eq_of_nnreal_lem, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (L.dist_finset_le_lem_11 w t hF hnpos aux_sym_6957 γ γ₀ hγ h_step_12288) g.fld_2271.le)
  have h1 := h_step_41736 1 (Or.inr rfl)
  have h0 := h_step_41736 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ L.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.aux_sym_1729.le
  have h_step_8065 : 0 ≤ g.β := g.fld_2271.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + L.n * g.β / sc.T + L.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * L.n * sc.e * g.β := by nlinarith [mul_nonneg he h_step_8065]
        have e2 : 2 * L.n * g.β / sc.T = L.n * g.β / sc.T + L.n * g.β / sc.T := by ring
        linarith

end AuxNs1641
end aux_sym_9833
