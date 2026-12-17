module

public import Proofs.Measure.MeasurableMeasureIntegralEq9
public import Proofs.Matrix.MatrixPrimeSqrt
public import Proofs.Submodule.SubmoduleLinearMapZmod7

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6342
open aux_sym_10020
variable {p : ℕ} [Fact p.Prime]

theorem aux_mem_lem_2080 {M M' : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) (B' : AuxNs857 p M') {𝒦 : Set (M.F × M'.F)}
    (h_step_11735 : AuxNs1320 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦) (hH : ∀ φ, AuxNs5229 p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦)
    {γ} (hγ : aux_sym_5666 p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (finsuppDef_53 p 0), B'.H γ (finsuppDef_53 p 0)) ∈ 𝒦 :=
  have h := B.aux_lem_5763 B' h_step_11735 1 0 (fun d hd => hF d fun e => hd (by simp [e, aux_sym_5910])) (fun φ hφ _ => hH φ hφ) hγ
  ⟨h.1 _ (aux_ne_zero_lem_5 0), h.2 _ (aux_lem_23404 0) (by simp [finsuppDef_57])⟩

theorem nnreal_lem_29 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {σ : Type} [Fintype σ] [DecidableEq σ] {n : σ → ℕ}
    (hn : Function.Injective n) : aux_sym_6440.AuxNs3561 (fun j : σ × {γ : ℝ → ℝ≥0 // aux_sym_5666 p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (finsuppDef_53 p (n j.1)) := by
  obtain ⟨𝒦, -, mem, aux_sym_10934⟩ := B.aux_lem_3432 (fun α => e p (n α)) (fun α => finsuppDef_53 p (n α))
    (fun _ => aux_lem_23404 _) (by simp [hn.eq_iff])
  exact ⟨fun j => B.aux_sym_2786 j.2.2 (aux_lem_23404 _) (by simp),
    fun i j => ⟨aux_sym_10934 _ _ i.2.2 _ (mem _ _ j.2.2).1, aux_sym_10934 _ _ i.2.2 _ (mem _ _ j.2.2).2⟩⟩

theorem aux_exists_lem_461 (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, AuxNs2807 t := by
  obtain ⟨c, hc⟩ := exists_injective_nat L
  refine ⟨fun l => ⟨Nat.pair (c l), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩, fun a b ne => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', e⟩
  exact ne (hc (Nat.pair_eq_pair.1 e).1).symm
theorem AuxNs2807.aux_injective_lem_2 {L : Type} {t : L → ℕ ↪ ℕ} (h : AuxNs2807 t) : Function.Injective fun l => t l 0 :=
  fun _ _ e => by_contra fun ne => Set.disjoint_left.1 (h ne) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : zmodPrimeDef_17 p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : AuxNs2807 s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : AuxNs2807 t)
include hq hs ht

theorem eventually_filter_eq_lem_3 : ∃ (M₀ : aux_sym_3844.{0} (aux_sym_7932 p)) (φ ψ : M₀.toAuxStruct26.Hom W.M.toAuxStruct26)
    (hφ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := W.M) (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S)
    (hψ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := W.M) (ψ.app Unit S) = aux_sym_3844.aux_sym_6360 S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, AuxNs5856 i y) → ∃ x, aux_sym_3844.aux_decl_926 φ hφ x = y (s α) ∧
      aux_sym_3844.aux_decl_926 ψ hψ x = (NNReal.sqrt (q α))⁻¹ • aux_sym_4518 Finset.univ fun l => y (t ⟨α, l⟩) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := eq_of_matrix_lem_546 (M := W.M) (N := W.M)
    {z | ∀ᶠ i in atTop, z = (0, 0) ∨ ∃ α y, AuxNs5856 i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • aux_sym_4518 Finset.univ fun l => y (t ⟨α, l⟩))}
    (.of_forall fun _ => .inl rfl) fun v z a hz => by
      obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
      have c : ∀ α l, AuxNs339 i (s α) (t ⟨α, l⟩) := fun α l => (AuxNs339.aux_nonempty_lem ..).some
      refine eq_of_matrix_sqrt_lem (I := fun α => finsetDef_233 p (s α) i) (fun _ _ ne => aux_lem_23406 (hs ne)) hq
        (fun α l => (c α l).move) (fun _ _ ne => aux_lem_23406 (ht ne)) v z a fun k => (hi k).imp_right ?_
      rintro ⟨α, y, hy, e⟩
      obtain ⟨x, on, hx⟩ := hy.aux_eq_lem_6926 (s α)
      exact ⟨α, x, on, by simp only [e, hx, hy.carry]⟩
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => h _ (hy.mono fun i hi => .inr ⟨α, y, hi, rfl⟩)⟩

theorem sqrt_nnreal_eq_lem [DecidableEq σ] (D : AuxNs413 W) : ∃ (M₀ : aux_sym_3844.{0} (aux_sym_7932 p)) (φ ψ : M₀.toAuxStruct26.Hom W.M.toAuxStruct26)
    (hφ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := W.M) (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S)
    (hψ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := W.M) (ψ.app Unit S) = aux_sym_3844.aux_sym_6360 S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // aux_sym_5666 p γ} → M₀.F), aux_sym_6440.AuxNs3561 x x' ∧ ∀ α γ,
      aux_sym_3844.aux_decl_926 φ hφ (x (α, γ)) = D.aux_sym_2265 γ.1 (aux_sym_271 p (s α 0)) ∧ aux_sym_3844.aux_decl_926 ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • aux_sym_4518 Finset.univ fun l => D.aux_sym_2265 (γ.1 ∘ aux_sym_7321 p √(q α)) (aux_sym_271 p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := eventually_filter_eq_lem_3 (W := W) hq hs ht
  have link : ∀ γ, aux_sym_5666 p γ → ∀ n, (D.B all).F γ (e p n) = D.aux_sym_2265 γ (aux_sym_271 p n) := fun γ hγ n => by
    rw [D.link all γ _ hγ (aux_ne_zero_lem_5 n), e, finsupp_eq_lem_8]; rfl
  have key : ∀ j : σ × {γ : ℝ → ℝ≥0 // aux_sym_5666 p γ}, ∃ x x', aux_sym_3844.aux_decl_926 φ hφ x = (D.B all).F j.2.1 (e p (s j.1 0)) ∧
      aux_sym_3844.aux_decl_926 φ hφ x' = (D.B all).H j.2.1 (finsuppDef_53 p (s j.1 0)) ∧ aux_sym_3844.aux_decl_926 ψ hψ x = (NNReal.sqrt (q j.1))⁻¹ •
        aux_sym_4518 Finset.univ fun l => D.aux_sym_2265 (j.2.1 ∘ aux_sym_7321 p √(q j.1)) (aux_sym_271 p (t ⟨j.1, l⟩ 0)) := by
    rintro ⟨α, γ, hγ⟩
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    have pos : 0 < NNReal.sqrt (q α) := by simpa using hq α
    obtain ⟨B, hB⟩ := aux_lem_8555 (D.B all) (s α)
    obtain ⟨B', hB'⟩ := aux_lem_18517 (D.B all) (t := fun l => t ⟨α, l⟩) (fun _ _ ne => ht (by simpa using ne)) pos
    have one : aux_sym_5666 p 1 := aux_sym_5666.const 1
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := aux_mem_lem_2080 B B' (aux_lem_31631 φ ψ hφ hψ)
      (fun d hd => (h α _ (eventually_filter_lem_26 D hd)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).1 d).symm) (hx.2.trans ((hB' 1 one).1 d hd).symm))
      (fun χ hχ => (h α _ (eventually_filter_lem_14 D hχ)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).2 χ).symm) (hx.2.trans ((hB' 1 one).2 χ hχ).symm)) hγ
    rw [(hB γ hγ).1, (hB' γ hγ).1 _ (aux_ne_zero_lem_5 0), aux_eq_lem_5739, Prod.mk.injEq] at hx
    rw [(hB γ hγ).2, aux_eq_lem_6930, Prod.mk.injEq] at hx'
    refine ⟨x, x', hx.1, hx'.1, hx.2.trans ?_⟩
    simp only [aux_eq_lem_5739, link _ (of_nnreal_lem_260 hγ (NNReal.coe_pos.2 pos))]
    rw [Real.coe_sqrt, NNReal.coe_natCast]
  choose x x' hx hx' h_step_40989 using key
  have comm := nnreal_lem_29 (D.B all) hs.aux_injective_lem_2
  refine ⟨M₀, φ, ψ, hφ, hψ, x, x', ⟨fun j => (aux_lem_8935 φ hφ).1 ?_, fun i j => ?_⟩,
    fun α γ => ⟨(hx _).trans (link _ γ.2 _), h_step_40989 _⟩⟩
  · rw [hx, hx']; exact comm.aux_sym_2786 j
  · rw [← aux_lem_13510 φ hφ, ← aux_lem_13510 φ hφ, hx, hx', hx, hx']; exact comm.aux_sym_10934 i j

end aux_sym_4249.aux_sym_1256.AuxNs6342
