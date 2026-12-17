module

public import Proofs.Measure.MeasurableMeasureIntegralEq42

public import Proofs.Matrix.MatrixZmodPrime43

public import Proofs.Submodule.SubmoduleLinearMapZmod20

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
export _root_.aux_sym_4249.aux_sym_1256.AuxNs857 (aux_lem_5763 aux_lem_3432 aux_sym_2786)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6342 (AuxNs2807 aux_lem_18517 aux_lem_8555 of_nnreal_lem_260)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_928 aux_lem_23404 aux_sym_7321 aux_eq_lem_6930 aux_eq_lem_5739)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs6342

open aux_sym_10020

variable {p : ℕ} [Fact p.Prime]

private theorem aux_lem_14910 {M₀ N : aux_sym_3844 (aux_sym_7932 p)} (φ : M₀.Hom N.toAuxStruct26)
    (hφ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S) {J : Type} {x x' : J → M₀.F}
    (h : aux_sym_6440.AuxNs3561 (fun j => aux_sym_3844.aux_decl_926 φ hφ (x j)) fun j => aux_sym_3844.aux_decl_926 φ hφ (x' j)) :
    aux_sym_6440.AuxNs3561 x x' := by
  refine ⟨fun j => (aux_sym_3844.aux_iff_lem_1520 φ hφ).1 (h.aux_sym_2786 j), fun i j => ?_⟩
  have o := (aux_sym_3844.aux_iff_lem_1520 φ hφ).1 (h.aux_sym_2786 i)
  obtain ⟨k, k'⟩ := h.aux_sym_10934 i j
  rw [(h.aux_sym_2786 i).aux_sym_6701, aux_sym_3844.aux_eq_lem_5471, aux_sym_3844.aux_eq_lem_5471] at k k'
  exact ⟨(o.aux_sym_6701 _).2 k, (o.aux_sym_6701 _).2 k'⟩

private theorem eq_of_nnreal_lem_314 {W : zmodPrimeDef_17 p} (D : AuxNs413 W) {γ : ℝ → NNReal} (hγ : aux_sym_5666 p γ)
    (n : ℕ) : (D.B AuxNs6342.all).F γ (e p n) = D.aux_sym_2265 γ (aux_sym_271 p n) := by
  rw [D.link _ _ _ hγ (by simp [e])]
  congr 1
  funext ω
  simp [aux_sym_198, e, Finsupp.sum_single_index]

theorem aux_mem_lem_2080 {M M' : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) (B' : AuxNs857 p M')
    {𝒦 : Set (M.F × M'.F)} (h_step_11735 : AuxNs1320 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦)
    (hH : ∀ φ, AuxNs5229 p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦) {γ} (hγ : aux_sym_5666 p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (finsuppDef_53 p 0), B'.H γ (finsuppDef_53 p 0)) ∈ 𝒦 := by
  have key := AuxNs857.aux_lem_5763 B B' h_step_11735 1 0 (fun d hd => hF d fun h0 => hd (by simp [aux_sym_5910, h0]))
    (fun φ hφ _ => by convert hH φ hφ using 3; rfl) hγ
  refine ⟨by simpa using key.1 (e p 0) (by simp [e]), ?_⟩
  convert key.2 (finsuppDef_53 p 0) (aux_lem_23404 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) using 3
  rfl

theorem nnreal_lem_29 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {σ : Type} [Fintype σ] [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) :
    aux_sym_6440.AuxNs3561 (fun j : σ × {γ : ℝ → ℝ≥0 // aux_sym_5666 p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (finsuppDef_53 p (n j.1)) := by
  obtain ⟨C, -, hmem, h_step_1592⟩ := AuxNs857.aux_lem_3432 B (fun α => e p (n α)) (fun α => finsuppDef_53 p (n α))
    (fun α => aux_lem_23404 _) (fun α β => by simp [aux_sym_928, hn.eq_iff])
  exact ⟨fun j => AuxNs857.aux_sym_2786 B j.2.2 (aux_lem_23404 _) (by simp [aux_sym_928]), fun i j =>
    ⟨h_step_1592 _ _ i.2.2 _ (hmem _ _ j.2.2).1, h_step_1592 _ _ i.2.2 _ (hmem _ _ j.2.2).2⟩⟩

theorem aux_exists_lem_461 (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, AuxNs2807 t := by
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin L
  refine ⟨fun l => ⟨fun m => Nat.pair (f l) m, fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩,
    fun a b hab => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', h⟩
  exact hab (f.injective (Fin.val_injective (Nat.pair_eq_pair.1 h).1.symm))

theorem AuxNs2807.aux_injective_lem_2 {L : Type} {t : L → ℕ ↪ ℕ} (h : AuxNs2807 t) :
    Function.Injective fun l => t l 0 := fun a b e =>
  by_contra fun hab => Set.disjoint_left.1 (h hab) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : zmodPrimeDef_17 p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : AuxNs2807 s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : AuxNs2807 t)

include hq hs ht

theorem eventually_filter_eq_lem_3 : ∃ (M₀ : aux_sym_3844.{0} (aux_sym_7932 p)) (φ ψ : M₀.toAuxStruct26.Hom W.M.toAuxStruct26)
    (hφ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := W.M) (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S)
    (hψ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := W.M) (ψ.app Unit S) = aux_sym_3844.aux_sym_6360 S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, AuxNs5856 i y) → ∃ x, aux_sym_3844.aux_decl_926 φ hφ x = y (s α) ∧
      aux_sym_3844.aux_decl_926 ψ hψ x = (NNReal.sqrt (q α))⁻¹ • aux_sym_4518 Finset.univ fun l => y (t ⟨α, l⟩) := by
  let R : Set (W.M.F × W.M.F) := {z | ∀ᶠ i in Filter.atTop, z = (0, 0) ∨
    ∃ (α : σ) (y : (ℕ ↪ ℕ) → W.M.F), AuxNs6342.AuxNs5856 i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • aux_sym_4518 Finset.univ fun l => y (t ⟨α, l⟩))}
  obtain ⟨M₀, φ, ψ, hφ, hψ, hR⟩ := AuxNs6342.eq_of_matrix_lem_546 R
    (Filter.Eventually.of_forall fun _ => Or.inl rfl) fun {ρ κ} _ _ v z a hz => by
    obtain ⟨i, hi⟩ := (Filter.eventually_all.2 fun k => hz k).exists
    refine AuxNs6342.eq_of_matrix_sqrt_lem (I := fun α => finsetDef_233 p (s α) i)
      (fun α β h => AuxNs6342.aux_lem_23406 (hs h)) hq
      (g := fun α k => AuxNs6342.aux_sym_9758 ((AuxNs6342.AuxNs339.aux_nonempty_lem i (s α) (t ⟨α, k⟩)).some.aux_sym_8265 p))
      (I' := fun α k => finsetDef_233 p (t ⟨α, k⟩) i) (fun α k => AuxNs6342.AuxNs339.move _)
      (fun a b h => AuxNs6342.aux_lem_23406 (ht h))
      v z a fun k => ?_
    rcases hi k with h0 | ⟨α, y, hy, hk⟩
    · exact Or.inl h0
    obtain ⟨x, hx, hxy⟩ := AuxNs6342.AuxNs5856.aux_eq_lem_6926 hy (s α)
    refine Or.inr ⟨α, x, hx, ?_⟩
    rw [hk, hxy]
    congr 2
    exact congrArg (aux_sym_4518 Finset.univ) (funext fun l => (hy.carry _ _ _).symm)
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => hR _ (hy.mono fun i hi => Or.inr ⟨α, y, hi, rfl⟩)⟩

theorem sqrt_nnreal_eq_lem [DecidableEq σ] (D : AuxNs413 W) :
    ∃ (M₀ : aux_sym_3844.{0} (aux_sym_7932 p)) (φ ψ : M₀.toAuxStruct26.Hom W.M.toAuxStruct26)
    (hφ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := W.M) (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S)
    (hψ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := W.M) (ψ.app Unit S) = aux_sym_3844.aux_sym_6360 S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // aux_sym_5666 p γ} → M₀.F), aux_sym_6440.AuxNs3561 x x' ∧ ∀ α γ,
      aux_sym_3844.aux_decl_926 φ hφ (x (α, γ)) = D.aux_sym_2265 γ.1 (aux_sym_271 p (s α 0)) ∧ aux_sym_3844.aux_decl_926 ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • aux_sym_4518 Finset.univ fun l =>
          D.aux_sym_2265 (γ.1 ∘ aux_sym_7321 p √(q α)) (aux_sym_271 p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, aux_sym_5406⟩ := eventually_filter_eq_lem_3 (W := W) hq hs ht
  set B := D.B AuxNs6342.all
  have key : ∀ j : σ × {γ // aux_sym_5666 p γ}, ∃ z : M₀.F × M₀.F,
      aux_sym_3844.aux_decl_926 φ hφ z.1 = B.F j.2 (e p (s j.1 0)) ∧
      aux_sym_3844.aux_decl_926 ψ hψ z.1 = (NNReal.sqrt (q j.1))⁻¹ •
        aux_sym_4518 Finset.univ (fun l => D.aux_sym_2265 (j.2 ∘ aux_sym_7321 p √(q j.1)) (aux_sym_271 p (t ⟨j.1, l⟩ 0))) ∧
      aux_sym_3844.aux_decl_926 φ hφ z.2 = B.H j.2 (finsuppDef_53 p (s j.1 0)) := by
    rintro ⟨α, γ, hγ⟩
    obtain ⟨B₁, hB₁⟩ := AuxNs6342.aux_lem_8555 B (s α)
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    obtain ⟨B₂, hB₂⟩ := AuxNs6342.aux_lem_18517 B (t := fun l : Fin (q α) => t ⟨α, l⟩)
      (fun a b hab => ht (by simpa using hab)) (NNReal.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))
    have hcast : ((NNReal.sqrt (q α) : NNReal) : ℝ) = √(q α : ℝ) := by simp
    obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := aux_mem_lem_2080 B₁ B₂ (AuxNs6342.aux_lem_31631 φ ψ hφ hψ)
      (fun d hd => by
        rw [(hB₁ 1 (aux_sym_5666.const 1)).1 d, (hB₂ 1 (aux_sym_5666.const 1)).1 d hd]
        exact (aux_sym_5406 α _ (AuxNs6342.eventually_filter_lem_26 D hd)).imp fun x h => Prod.ext h.1 h.2)
      (fun φ' hφ' => by
        rw [(hB₁ 1 (aux_sym_5666.const 1)).2 φ', (hB₂ 1 (aux_sym_5666.const 1)).2 φ' hφ']
        exact (aux_sym_5406 α _ (AuxNs6342.eventually_filter_lem_14 D hφ')).imp fun x h => Prod.ext h.1 h.2) hγ
    simp only [Prod.mk.injEq] at hx hx'
    refine ⟨(x, x'), by rw [hx.1, (hB₁ γ hγ).1, aux_eq_lem_5739], ?_, by rw [hx'.1, (hB₁ γ hγ).2, aux_eq_lem_6930]⟩
    rw [hx.2, (hB₂ γ hγ).1 _ (by simp [e])]
    congr 2
    funext l
    rw [aux_eq_lem_5739, ← hcast, eq_of_nnreal_lem_314 D (hcast ▸ of_nnreal_lem_260 hγ (by simpa using hq α))]
  choose z hz using key
  refine ⟨M₀, φ, ψ, hφ, hψ, fun j => (z j).1, fun j => (z j).2, aux_lem_14910 φ hφ ?_,
    fun α γ => ⟨(hz (α, γ)).1.trans (eq_of_nnreal_lem_314 D γ.2 _), (hz (α, γ)).2.1⟩⟩
  rw [show (fun j => aux_sym_3844.aux_decl_926 φ hφ (z j).1) = _ from funext fun j => (hz j).1,
    show (fun j => aux_sym_3844.aux_decl_926 φ hφ (z j).2) = _ from funext fun j => (hz j).2.2]
  exact nnreal_lem_29 B (n := fun α => s α 0) (AuxNs6342.AuxNs2807.aux_injective_lem_2 hs)

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
