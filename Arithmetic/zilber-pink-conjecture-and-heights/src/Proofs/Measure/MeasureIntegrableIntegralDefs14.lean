module

public import Proofs.Measure.MeasureZmodPrimeEq74

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
export _root_.aux_sym_4249.aux_sym_1256.AuxNs857 (aux_sym_8892 aux_eq_lem_8159 aux_sym_3689 eq_of_zmod_lem_299 AuxNs3975 aux_sym_4246)
export _root_.aux_sym_4249.aux_sym_1256.AuxNs857 (aux_lem_3759 aux_eq_zero_lem_292)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857.AuxNs3975
export _root_.aux_sym_4249.aux_sym_1256.AuxNs857.AuxNs3975 (aux_sym_8338)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857.AuxNs3975
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (Eqv auxDef_10189 AuxNs2970 aux_sym_6945 AuxNs5943 Le)
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs1023 AuxStruct273 dist_finset_eq_lem_9 AuxNs2429 aux_sym_4518 aux_sym_6925)
export _root_.aux_sym_4249.aux_sym_1256 (conj' aux_lem_9745 aux_le_lem_491 of_dist_lem_10 aux_sym_4010 finsetDef_233)
export _root_.aux_sym_4249.aux_sym_1256 (aux_lem_8376 aux_eq_lem_12804 aux_sym_297)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (aux_lem_2523 aux_lem_17925)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_34 (mono)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs3846
export _root_.aux_sym_4249.aux_sym_1256.AuxNs3846 (g)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs3846
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1023
export _root_.aux_sym_4249.aux_sym_1256.AuxNs1023 (box)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1023
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Renaming
export _root_.aux_sym_4249.aux_sym_1256.Renaming (eq_of_finset_lem_117)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Renaming
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxStruct53
export _root_.aux_sym_4249.AuxStruct53 (IsDense)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxStruct53
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355 aux_sym_2444

variable {p : ℕ} [Fact p.Prime]

structure AuxNs413 (W : zmodPrimeDef_17 p) where
  aux_sym_2265 : (ℝ → ℝ≥0) → (aux_sym_1797 → ZMod p) → W.M.F
  eqv : ∀ γ, aux_sym_5666 p γ → Eqv (aux_sym_2265 γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → AuxNs857 p W.M
  aux_sym_5494 : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, aux_sym_5666 p γ → d ≠ 0 → (B ι).F γ d = aux_sym_2265 γ (aux_sym_198 p ι d)
  one : ∀ e, AuxNs2909 e → aux_sym_2265 1 e = aux_sym_9505 W e
  finsupp_fld : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = aux_sym_9505 W (zmodDef_244 ι i φ) ⊞₂ finsetDef_215 W (finsetDef_233 p ι i)

variable {W : zmodPrimeDef_17 p}

private theorem aux_ne_zero_lem_976 (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

private theorem aux_sym_3973 (g : auxDef_4947) (x y : W.M.F) : aux_sym_10020.aux_sym_6129 (g • x) (g • y) = aux_sym_10020.aux_sym_6129 x y :=
  aux_sym_3844.aux_eq_lem_15852 _ (W.fld_1840 g Unit) x y

private theorem aux_eq_lem_14221 {Γ : Type} [Fintype Γ] {E E' : aux_sym_1797 → Γ}
    (h : AuxNs2909 E) (h' : AuxNs2909 E') : ∃ g : auxDef_4947, aux_decl_574 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

private theorem eq_of_zmod_lem_302 {E : aux_sym_1797 → ZMod p} (hE : AuxNs2909 E) :
    ∃ g : auxDef_4947, aux_decl_574 g (aux_sym_198 p (.refl ℕ) (e p 0)) = E :=
  aux_eq_lem_14221 (aux_sym_2444.aux_lem_22160 (ι := .refl ℕ) (aux_ne_zero_lem_976 0)) hE

private theorem eq_of_nnreal_lem_75 (D : AuxNs413 W) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (ι : ℕ ↪ ℕ) {d : auxDef_270 p}
    (hd : d ≠ 0) (g : auxDef_4947) :
    D.aux_sym_2265 γ (aux_decl_574 g (aux_sym_198 p ι d)) = ((D.B ι).move g).F γ d := by
  rw [AuxNs857.aux_eq_lem_14042, D.link ι γ d hγ hd, D.eqv γ hγ g _ (aux_sym_2444.aux_lem_22160 hd)]

private theorem aux_lem_10606 (D : AuxNs413 W) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) {E : aux_sym_1797 → ZMod p} {g : auxDef_4947}
    (hg : aux_decl_574 g (aux_sym_198 p (.refl ℕ) (e p 0)) = E) :
    D.aux_sym_2265 γ E = ((D.B (.refl ℕ)).move g).F γ (e p 0) := by
  rw [← hg, eq_of_nnreal_lem_75 D hγ _ (aux_ne_zero_lem_976 0)]

private theorem of_finset_lem_315 [AuxStruct53.IsDense W] (D : AuxNs413 W) {ι : ℕ ↪ ℕ} {I : Finset aux_sym_247}
    (hι : ∀ l, aux_sym_225 p (ι l) ∉ I) {y : W.M.F} (hy : AuxNs6681 I y) : (D.B ι).AuxNs3975 y := by
  refine AuxNs857.aux_lem_3759 (D.B ι) (fun d hd => ?_) (fun φ hφ => ?_)
  · rw [D.link ι 1 d aux_sym_2444.aux_lem_24873 hd, D.one _ (aux_sym_2444.aux_lem_22160 hd), aux_sym_876]
    exact (eq_zero_of_finset_lem_24 (aux_sym_2444.of_finset_lem_251 fun l _ => hι l)
      (aux_lem_8376.aux_sym_3123 _ (aux_sym_2444.aux_lem_22160 hd)) (aux_sym_2444.of_finset_lem_204 subset_rfl) hy).ge
  · obtain ⟨i, hi⟩ := Filter.eventually_atTop.1 hφ.2
    rw [D.finsupp_fld ι φ i (fun l hl => hi l hl) hφ.1, aux_sym_876]
    exact (eq_zero_of_finset_lem_24 (aux_sym_2444.of_finset_lem_251 fun l _ => hι l)
      (aux_sym_2444.of_finset_lem_177 (Finset.range i) φ) (aux_sym_2444.of_finset_lem_371 _ _) hy).ge

private theorem aux_lem_27613 [W.IsDense] (D : AuxNs413 W) {y : W.M.F} (hy : aux_sym_6945 y) :
    (D.B (.refl ℕ)).AuxNs3975 y :=
  of_finset_lem_315 D (I := ∅) (fun _ => by simp) fun g _ _ _ => hy g

private theorem of_zmod_nnreal_lem_46 [W.IsDense] (D : AuxNs413 W) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
    {E : aux_sym_1797 → ZMod p} (hE : AuxNs2909 E) : AuxNs3846 (D.aux_sym_2265 γ E) := by
  intro y hy
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_302 hE
  have hK := aux_lem_27613 D hy
  rw [aux_lem_10606 D hγ hg, AuxNs857.aux_eq_lem_14042, ← hy g, aux_sym_3973, aux_sym_10020.aux_sym_876,
    (AuxNs857.AuxNs3975.aux_sym_8338 hK hγ).1 (e p 0) (aux_ne_zero_lem_976 0)]

private theorem eq_of_zmod_lem_202 (ι : ℕ ↪ ℕ) (c : ZMod p) (d : auxDef_270 p) :
    aux_sym_198 p ι (c • d) = fun ω => c * aux_sym_198 p ι d ω := by
  funext ω
  simp only [aux_sym_198]
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

private theorem aux_sym_3022 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) : aux_sym_5666 p (c • γ) :=
  hγ.smul c

private theorem of_nnreal_lem_141 {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    aux_sym_5666 p (γ + γ') :=
  hγ.add hγ'

private theorem of_nnreal_lem_5 {γ γ' : ℝ → ℝ≥0} (hγ' : aux_sym_5666 p γ') (hγ : aux_sym_5666 p γ) :
    aux_sym_5666 p (γ' - γ) :=
  hγ'.aux_sym_60 hγ.1

private theorem aux_ne_zero_lem_683 : e p 0 + e p 1 ≠ 0 :=
  Finsupp.ne_iff.2 ⟨0, by simp [e]⟩

private theorem aux_eq_lem_11240 (ι : ℕ ↪ ℕ) (d d' : auxDef_270 p) :
    aux_sym_198 p ι (d + d') = fun ω => aux_sym_198 p ι d ω + aux_sym_198 p ι d' ω := by
  funext ω
  simp only [aux_sym_198]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

private theorem aux_sym_7451 (g : auxDef_4947) (x y : W.M.F) :
    g • aux_sym_10020.box x y = aux_sym_10020.box (g • x) (g • y) :=
  aux_sym_3844.aux_sym_1736 _ (W.fld_1840 g Unit) x y

private theorem aux_lem_8769 :
    Indep (aux_sym_198 p (.refl ℕ) (e p 0)) (aux_sym_198 p (.refl ℕ) (e p 1)) :=
  (aux_sym_3104.1 (aux_sym_2444.aux_lem_10183 aux_sym_2444.lin_indep_zmod_lem_2)).2.2

private theorem aux_lem_32022 {x y : (aux_sym_1797 → ZMod p) → W.M.F}
    (hx : ∀ (g : auxDef_4947) {d : auxDef_270 p}, d ≠ 0 → x (aux_decl_574 g (aux_sym_198 p (.refl ℕ) d)) = g • x (aux_sym_198 p (.refl ℕ) d))
    (hy : ∀ (g : auxDef_4947) {d : auxDef_270 p}, d ≠ 0 → y (aux_decl_574 g (aux_sym_198 p (.refl ℕ) d)) = g • y (aux_sym_198 p (.refl ℕ) d))
    (h : aux_sym_10020.box (x (aux_sym_198 p (.refl ℕ) (e p 0 + e p 1))) (y (aux_sym_198 p (.refl ℕ) (e p 1))) =
      aux_sym_10020.box (x (aux_sym_198 p (.refl ℕ) (e p 0))) (y (aux_sym_198 p (.refl ℕ) (e p 1)))) :
    Le x y := by
  intro E E' h_step_40091
  have h0 := aux_sym_2444.aux_lem_10183 (ι := .refl ℕ) (aux_sym_2444.lin_indep_zmod_lem_2 (p := p))
  obtain ⟨g, rfl, rfl⟩ := aux_sym_1069.aux_lem_2523 h0.1 h_step_40091.1 fun c => (h0.2 c).trans (h_step_40091.2 c).symm
  have hsum : (fun ω => aux_decl_574 g (aux_sym_198 p (.refl ℕ) (e p 0)) ω + aux_decl_574 g (aux_sym_198 p (.refl ℕ) (e p 1)) ω) =
      aux_decl_574 g (aux_sym_198 p (.refl ℕ) (e p 0 + e p 1)) := by
    rw [aux_eq_lem_11240]; rfl
  rw [hsum, hx g aux_ne_zero_lem_683, hx g (aux_ne_zero_lem_976 0), hy g (aux_ne_zero_lem_976 1), ← aux_sym_7451,
    ← aux_sym_7451, h]

private theorem aux_mem_lem_2581 (D : AuxNs413 W) : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [ae_iff, ← D.aux_sym_5494 (.refl ℕ)]; exact AuxNs857.aux_eq_zero_lem_292 _

namespace AuxNs413

variable [W.IsDense] (D : AuxNs413 W) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
  {e e' : aux_sym_1797 → ZMod p}

include hγ

theorem smul (he : AuxNs2909 e) (c : ℝ≥0) : D.aux_sym_2265 (c • γ) e = c • D.aux_sym_2265 γ e := by
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_302 he
  rw [aux_lem_10606 D (aux_sym_3022 c hγ) hg, aux_lem_10606 D hγ hg, AuxNs857.aux_sym_3689 _ hγ c (aux_ne_zero_lem_976 0)]

section Two

include hγ'

theorem add (he : AuxNs2909 e) : D.aux_sym_2265 (γ + γ') e = D.aux_sym_2265 γ e ⊞₂ D.aux_sym_2265 γ' e := by
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_302 he
  rw [aux_lem_10606 D (of_nnreal_lem_141 hγ hγ') hg, aux_lem_10606 D hγ hg, aux_lem_10606 D hγ' hg,
    AuxNs857.aux_sym_8892 _ hγ hγ' (aux_ne_zero_lem_976 0)]

theorem aux_sym_4277 (he : AuxNs2909 e) : aux_sym_6129 (D.aux_sym_2265 γ e) (D.aux_sym_2265 γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_302 he
  rw [aux_lem_10606 D hγ hg, aux_lem_10606 D hγ' hg, AuxNs857.aux_eq_lem_7142 _ hγ hγ' (aux_ne_zero_lem_976 0)]
  exact congrArg (fun m => ∫ μ, (γ μ * γ' μ : ℝ) ∂m) (D.aux_sym_5494 _)

theorem congr (he : AuxNs2909 e) (h : γ =ᵐ[D.m] γ') : D.aux_sym_2265 γ e = D.aux_sym_2265 γ' e := by
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_302 he
  rw [aux_lem_10606 D hγ hg, aux_lem_10606 D hγ' hg,
    AuxNs857.aux_eq_lem_8159 _ hγ hγ' ((D.aux_sym_5494 (.refl ℕ)).symm ▸ h) (aux_ne_zero_lem_976 0)]

end Two

omit hγ

theorem aux_sym_256 (he : AuxNs2909 e) : D.aux_sym_2265 0 e = 0 := by
  rw [show (0 : ℝ → ℝ≥0) = (0 : ℝ≥0) • (1 : ℝ → ℝ≥0) from (zero_smul _ _).symm,
    D.smul aux_sym_2444.aux_lem_24873 he]
  exact aux_sym_10020.zero_smul' _

end AuxNs413

private theorem aux_sym_2419 [W.IsDense] (D : AuxNs413 W) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
    (hγ' : aux_sym_5666 p γ') (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    aux_sym_10020.box (D.aux_sym_2265 γ (aux_sym_198 p (.refl ℕ) (e p 0 + e p 1))) (D.aux_sym_2265 γ' (aux_sym_198 p (.refl ℕ) (e p 1))) =
      aux_sym_10020.box (D.aux_sym_2265 γ (aux_sym_198 p (.refl ℕ) (e p 0))) (D.aux_sym_2265 γ' (aux_sym_198 p (.refl ℕ) (e p 1))) := by
  have h_step_23455 := aux_sym_2444.aux_lem_22160 (ι := .refl ℕ) (aux_ne_zero_lem_976 (p := p) 0)
  have aux_sym_8118 := aux_sym_2444.aux_lem_22160 (ι := .refl ℕ) (aux_ne_zero_lem_976 (p := p) 1)
  have hfix : ∀ {β : ℝ → ℝ≥0}, aux_sym_5666 p β →
      aux_sym_1256.aux_sym_34 (aux_sym_198 p (.refl ℕ) (e p 1)) (D.aux_sym_2265 β (aux_sym_198 p (.refl ℕ) (e p 1))) :=
    fun hβ g hg => by rw [D.eqv _ hβ g _ aux_sym_8118, hg]
  have hshift : AuxNs1023 0 (D.aux_sym_2265 γ) (aux_sym_198 p (.refl ℕ) (e p 1)) id
      (D.aux_sym_2265 γ (aux_sym_198 p (.refl ℕ) (e p 1))) :=
    of_dist_lem_10 (D.eqv γ hγ) (hfix hγ) h_step_23455 aux_lem_8769 (by
      simp only [id]
      rw [← aux_eq_lem_11240, ← D.link _ γ _ hγ aux_ne_zero_lem_683,
        ← D.link _ γ _ hγ (aux_ne_zero_lem_976 0), ← D.link _ γ _ hγ (aux_ne_zero_lem_976 1),
        AuxNs857.aux_sym_4246 _ hγ aux_sym_2444.lin_indep_zmod_lem_2, dist_self])
  have hsub := of_nnreal_lem_5 hγ' hγ
  have hsplit : D.aux_sym_2265 γ' (aux_sym_198 p (.refl ℕ) (e p 1)) =
      aux_sym_10020.box (D.aux_sym_2265 γ (aux_sym_198 p (.refl ℕ) (e p 1))) (D.aux_sym_2265 (γ' - γ) (aux_sym_198 p (.refl ℕ) (e p 1))) := by
    rw [← D.add hγ hsub aux_sym_8118,
      D.congr (of_nnreal_lem_141 hγ hsub) hγ' aux_sym_8118
        ((aux_mem_lem_2581 D).mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))]
  rw [aux_eq_lem_11240, hsplit]
  exact dist_le_zero.1
    (AuxNs1023.box ⟨D.eqv γ hγ, fun _ hE => of_zmod_nnreal_lem_46 D hγ hE⟩ (hfix hγ) (hfix hsub) hshift _ h_step_23455
      aux_lem_8769)

private theorem aux_eq_lem_8772 {Γ : Type} (g h : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 (g * h) Z = aux_decl_574 g (aux_decl_574 h Z) := rfl

private theorem aux_eq_lem_8712 {X Γ : Type} [MulAction auxDef_4947 X] {E₀ : aux_sym_1797 → Γ} {y : X} (hy : aux_sym_34 E₀ y) (g : auxDef_4947) :
    auxDef_13770 E₀ y (aux_decl_574 g E₀) = g • y := by
  have h : ∃ k : auxDef_4947, aux_decl_574 k E₀ = aux_decl_574 g E₀ := ⟨g, rfl⟩
  rw [auxDef_13770, dite_eq_left h]
  have hfix : aux_decl_574 (g⁻¹ * h.choose) E₀ = E₀ := by
    rw [aux_eq_lem_8772, h.choose_spec, ← aux_eq_lem_8772, inv_mul_cancel]; rfl
  rw [← mul_inv_cancel_left g h.choose, mul_smul, hy _ hfix]

private theorem aux_lem_23252 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → aux_sym_1797 → Γ}
    (hE : AuxNs2909 fun ω α => E α ω) (a : σ) : AuxNs2909 (E a) :=
  (aux_sym_3104.1 (aux_sym_1069.aux_lem_17925 hE (Equiv.piSplitAt a fun _ => Γ))).1

private theorem aux_lem_722 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → aux_sym_1797 → Γ}
    (hE : AuxNs2909 fun ω α => E α ω) : AuxNs2970 E := by
  refine ⟨fun α => (aux_lem_23252 hE α).1, fun c => ?_⟩
  rw [show (fun ω => ∀ α, E α ω = c α) = fun ω => (fun α => E α ω) = c from
    funext fun ω => propext funext_iff.symm, hE.2 c,
    Finset.prod_congr rfl fun α _ => (aux_lem_23252 hE α).2 (c α)]
  simp

private theorem aux_lem_29309 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) : Indep Z fun _ : aux_sym_1797 => () :=
  ⟨aux_sym_5944, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [aux_sym_297]⟩

private theorem aux_lem_25878 {p : ℕ} : aux_sym_5666 p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

private theorem aux_sym_75 {p : ℕ} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) m := by
  obtain ⟨B, hB⟩ := hγ.2
  obtain ⟨B', hB'⟩ := hγ'.2
  refine Integrable.of_bound ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable)
    (B * B' : ℝ≥0) ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from ae_iff.2 hm).mono fun μ hμ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hB ⟨μ, hμ, rfl⟩) (hB' ⟨μ, hμ, rfl⟩)

private theorem aux_sym_670 {X : Type} [MetricSpace X] [aux_sym_4249.aux_sym_10020 X] [aux_sym_4249.AuxNs355 X] {σ : Type}
    (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • aux_sym_4518 s u = aux_sym_4518 s fun i => c • u i := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => exact aux_sym_4249.aux_sym_10020.eq_zero_of_nnreal_lem c
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_4249.aux_sym_10020.aux_sym_7451, ih]

private theorem aux_lem_1273 {Γ Δ : Type} {X : aux_sym_1797 → Γ} {Y : aux_sym_1797 → Δ} {J I : Set aux_sym_247}
    (hX : DependsOn X J) (hY : DependsOn Y I) : DependsOn (aux_sym_352 X Y) (J ∪ I) :=
  fun _ _ h => Prod.ext (hX fun i hi => h i (Or.inl hi)) (hY fun i hi => h i (Or.inr hi))

private theorem aux_lem_21046 {Γ Δ : Type} {X : aux_sym_1797 → Γ} {Y : aux_sym_1797 → Δ} (hX : Loc X) (hY : Loc Y) : Loc (aux_sym_352 X Y) :=
  hX.elim fun J aux_sym_5952 => hY.elim fun I hI => ⟨J ∪ I, by simpa using aux_lem_1273 aux_sym_5952 hI⟩

private theorem aux_lem_6013 {Γ : Type} {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247}
    (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) {y : W.M.F} (hy : aux_sym_34 Z y) : AuxNs6681 I y :=
  fun g _ hg hI => hy g (Renaming.eq_of_finset_lem_117 hg hI.symm aux_sym_5944)

private theorem ne_zero_of_zmod_lem_5 (v : OnePoint (ZMod p)) : zmodDef_303 p (e p 0) (e p 1) v ≠ 0 := by
  match v with
  | none => exact Finsupp.single_ne_zero.2 one_ne_zero
  | some s => exact fun h => by simpa [zmodDef_303, e] using congrArg (fun d : auxDef_270 p => d 0) h

private theorem eq_of_zmod_lem_282 (ι : ℕ ↪ ℕ) (v : OnePoint (ZMod p)) :
    aux_sym_198 p ι (zmodDef_303 p (e p 0) (e p 1) v) = aux_sym_4010 (aux_sym_198 p ι (e p 0)) (aux_sym_198 p ι (e p 1)) v := by
  funext ω
  match v with
  | none => rfl
  | some s =>
    simp only [zmodDef_303, aux_sym_4010, ZMod.natCast_zmod_val]
    rw [aux_sym_2444.aux_lem_11449, map_add, map_smul, ← aux_sym_2444.aux_lem_11449, ← aux_sym_2444.aux_lem_11449, smul_eq_mul]

private theorem eq_of_finset_lem_228 {X σ : Type} [MetricSpace X] [aux_sym_4249.aux_sym_10020 X] [aux_sym_4249.AuxNs355 X]
    [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i, i ≠ a → u i = 0) :
    aux_sym_4518 s u = u a := by
  have key : ∀ l : List σ, l.Nodup →
      (l.map u).foldr (fun x y => aux_sym_4249.aux_sym_10020.box x y) 0 = if a ∈ l then u a else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      by_cases h : b = a
      · subst h; simp [hb, ih hl, aux_sym_4249.aux_sym_10020.aux_sym_4274]
      · simp [Ne.symm h, hu b h, ih hl, aux_sym_4249.aux_sym_10020.aux_sym_3680]
  simpa [aux_sym_4518, ha] using key _ s.nodup_toList

private theorem eq_of_zmod_prime_lem_27 {p : ℕ} [Fact (Nat.Prime p)] {W : zmodPrimeDef_17 p}
    [aux_sym_4249.AuxStruct53.IsDense W] (D : AuxNs413 W) {e : aux_sym_1797 → ZMod p} (he : AuxNs2909 e) :
    AuxNs5943 {x | ∃ γ, aux_sym_5666 p γ ∧ x = D.aux_sym_2265 γ e} where
  zero := ⟨0, aux_lem_25878, (D.aux_sym_256 he).symm⟩
  smul c := by rintro _ ⟨γ, hγ, rfl⟩; exact ⟨c • γ, aux_sym_3022 c hγ, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', of_nnreal_lem_141 hγ hγ', (D.add hγ hγ' he).symm⟩

private theorem aux_sym_9578 {p : ℕ} [Fact (Nat.Prime p)] {W : zmodPrimeDef_17 p} (D : AuxNs413 W)
    {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) {e : aux_sym_1797 → ZMod p} (he : AuxNs2909 e) : aux_sym_34 e (D.aux_sym_2265 γ e) :=
  fun g hg => by rw [D.eqv γ hγ g e he, hg]

theorem aux_lem_16472 [W.IsDense] : Nonempty (AuxNs413 W) := by
  have hU := aux_sym_2444.aux_lem_22160 (ι := .refl ℕ) (aux_ne_zero_lem_976 (p := p) 0)
  have h_step_38548 : ∀ γ, aux_sym_5666 p γ → aux_sym_34 (aux_sym_198 p (.refl ℕ) (e p 0)) ((aux_sym_2444.aux_sym_8417 W (.refl ℕ)).F γ (e p 0)) :=
    fun γ hγ => aux_sym_2444.aux_lem_24014 hγ (aux_ne_zero_lem_976 0)
  exact ⟨{
    aux_sym_2265 := fun γ => auxDef_13770 (aux_sym_198 p (.refl ℕ) (e p 0)) ((aux_sym_2444.aux_sym_8417 W (.refl ℕ)).F γ (e p 0))
    eqv := fun γ hγ g E hE => by
      obtain ⟨k, rfl⟩ := aux_eq_lem_14221 hU hE
      rw [aux_eq_lem_8712 (h_step_38548 γ hγ), ← aux_eq_lem_8772, aux_eq_lem_8712 (h_step_38548 γ hγ), mul_smul]
    m := (aux_sym_2444.aux_sym_8417 W (.refl ℕ)).m
    B := aux_sym_2444.aux_sym_8417 W
    aux_sym_5494 := fun ι => aux_sym_2444.aux_eq_lem_6653 W ι (.refl ℕ)
    link := fun ι γ d hγ hd => aux_sym_2444.aux_eq_lem_4180 hγ (.refl ℕ) ι hd
    one := fun E hE => by
      obtain ⟨g, rfl⟩ := aux_eq_lem_14221 hU hE
      rw [aux_eq_lem_8712 (h_step_38548 1 aux_sym_2444.aux_lem_24873) g,
        aux_sym_2444.aux_eq_lem_14770 (aux_ne_zero_lem_976 0), aux_sym_7913 g hU.1]
    finsupp_fld := fun ι φ i hφ aux_sym_8036 =>
      aux_sym_2444.eq_of_finset_lem_266 aux_sym_8036 (aux_sym_2444.finset_finsupp_iff_lem.2 hφ) }⟩

namespace AuxNs413

variable [W.IsDense] (D : AuxNs413 W) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
  {e e' : aux_sym_1797 → ZMod p}

private def aux_sym_317 {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] auxDef_270 p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1

include hγ

theorem aux_sym_2841 : AuxStruct273 (D.aux_sym_2265 γ) := ⟨D.eqv γ hγ, fun _ hE => of_zmod_nnreal_lem_46 D hγ hE⟩

theorem aux_sym_303 (he : AuxNs2909 e) {c : ZMod p} (hc : c ≠ 0) : D.aux_sym_2265 γ (fun ω => c * e ω) = D.aux_sym_2265 γ e := by
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_302 he
  subst hg
  have hc' : (fun ω => c * aux_decl_574 g (aux_sym_198 p (.refl ℕ) (aux_sym_1256.e p 0)) ω) =
      aux_decl_574 g (aux_sym_198 p (.refl ℕ) (c • aux_sym_1256.e p 0)) := by
    rw [eq_of_zmod_lem_202]; rfl
  rw [hc', eq_of_nnreal_lem_75 D hγ _ (smul_ne_zero hc (aux_ne_zero_lem_976 0)),
    eq_of_nnreal_lem_75 D hγ _ (aux_ne_zero_lem_976 0), AuxNs857.eq_of_zmod_lem_299 _ hγ hc]

section Two

include hγ'

theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.aux_sym_2265 γ) (D.aux_sym_2265 γ') :=
  aux_lem_32022 (fun g _ hd => (D.eqv γ hγ g _ (aux_sym_2444.aux_lem_22160 hd)).symm)
    (fun g _ hd => (D.eqv γ' hγ' g _ (aux_sym_2444.aux_lem_22160 hd)).symm)
    (aux_sym_2419 D hγ hγ' h)

end Two

theorem aux_sym_127 (he : AuxNs2909 e) : aux_sym_6129 (aux_sym_9505 W e) (D.aux_sym_2265 γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  have h := D.aux_sym_4277 aux_sym_2444.aux_lem_24873 hγ he
  rw [D.one e he] at h
  simpa using h

theorem aux_sym_10656 {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.aux_sym_2265 γ) fun e => ϱ • aux_sym_9505 W e := by
  have h_step_2350 := aux_sym_3022 ϱ (aux_sym_2444.aux_lem_24873 (p := p))
  refine aux_lem_32022 (fun g _ hd => (D.eqv γ hγ g _ (aux_sym_2444.aux_lem_22160 hd)).symm)
    (fun g d _ => ?_) ?_
  · rw [← aux_sym_7913 g (aux_sym_2444.aux_lem_4491 d)]; exact (aux_sym_3844.aux_sym_10195 _ (W.fld_1840 g Unit) _ _).symm
  · have aux_sym_8118 := aux_sym_2444.aux_lem_22160 (ι := .refl ℕ) (aux_ne_zero_lem_976 (p := p) 1)
    rw [← D.one _ aux_sym_8118, ← D.smul aux_sym_2444.aux_lem_24873 aux_sym_8118]
    exact aux_sym_2419 D hγ h_step_2350 fun μ hμ => by simpa using h μ hμ

omit hγ

theorem log_eq_zero_lem_7 : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have h_step_38824 : D.m.real Set.univ = Real.log p := by
    have hU := aux_sym_2444.aux_lem_22160 (ι := .refl ℕ) (aux_ne_zero_lem_976 (p := p) 0)
    have h := D.aux_sym_4277 aux_sym_2444.aux_lem_24873 aux_sym_2444.aux_lem_24873 hU
    rw [D.one _ hU, aux_sym_10020.aux_sym_2604, aux_eq_lem_12804 hU.1] at h
    simp only [Pi.one_apply, NNReal.coe_one, mul_one, integral_const, smul_eq_mul] at h
    rw [← h, H, finsum_eq_sum_of_fintype]
    simp only [hU.2, ZMod.card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog,
      one_div, Real.log_inv]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    field_simp
  refine ⟨⟨lt_top_iff_ne_top.2 fun htop => ?_⟩, D.aux_sym_5494 (.refl ℕ) ▸ AuxNs857.aux_eq_zero_lem_292 _, h_step_38824⟩
  rw [measureReal_def, htop, ENNReal.toReal_top] at h_step_38824
  exact (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne h_step_38824

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ (∀ γ α, aux_sym_5666 p γ → D.aux_sym_2265 γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, AuxNs3846 x ∧ aux_sym_34 (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, aux_sym_5666 p (γ α)) ∧ x = aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (γ α) (E α) := by
  have hu : ∀ α, AuxNs2909 (E α) := aux_lem_23252 hE
  obtain ⟨hfin, hsupp, -⟩ := D.log_eq_zero_lem_7
  have h0 : aux_sym_34 (fun _ : aux_sym_1797 => ()) (0 : W.M.F) :=
    fun g _ => (aux_eq_lem_13789 Set.univ).1.zero g (Set.mem_univ g)
  let S : (σ → ℝ → ℝ≥0) → W.M.F := fun γ => aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (γ α) (E α)
  have prod : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, aux_sym_5666 p (γ α)) → (∀ α, aux_sym_5666 p (γ' α)) → AuxNs3846 (S γ) ∧
      aux_sym_6129 (S γ) (S γ') = ∑ α, aux_sym_6129 (D.aux_sym_2265 (γ α) (E α)) (D.aux_sym_2265 (γ' α) (E α)) ∧ S γ ⊞₂ S γ' = S (γ + γ') := by
    intro γ γ' hγ hγ'
    obtain ⟨hN, -, hip, aux_sym_903⟩ := dist_finset_eq_lem_9 (aux_lem_722 hE) (aux_lem_29309 hE.1)
      (fun α => eq_of_zmod_prime_lem_27 D (hu α))
      (by rintro α _ ⟨β, hβ, rfl⟩; exact ⟨(D.aux_sym_2841 hβ).aux_sym_3123 _ (hu α), aux_sym_9578 D hβ (hu α)⟩)
      (x := fun α => D.aux_sym_2265 (γ α) (E α)) (x' := fun α => D.aux_sym_2265 (γ' α) (E α))
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) h0 h0
    simp only [aux_sym_4249.aux_sym_10020.aux_sym_4274, aux_sym_4249.aux_sym_10020.aux_eq_zero_lem_235, add_zero] at hip
    exact ⟨hN, hip, aux_sym_903.trans
      (congrArg _ (funext fun α => (D.add (hγ α) (hγ' α) (hu α)).symm))⟩
  refine ⟨{x | ∃ γ : σ → ℝ → ℝ≥0, (∀ α, aux_sym_5666 p (γ α)) ∧ x = S γ}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
    fun x hx => hx⟩
  · refine ⟨fun _ => 0, fun _ => aux_lem_25878, ?_⟩
    simpa [S, D.aux_sym_256 (hu _), aux_sym_4249.aux_sym_10020.nnreal_eq_zero_lem_2] using
      aux_sym_670 (0 : ℝ≥0) Finset.univ fun _ : σ => (0 : W.M.F)
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨fun α => c • γ α, fun α => aux_sym_3022 c (hγ α), (aux_sym_670 _ _ _).trans
      (congrArg _ (funext fun α => (D.smul (hγ α) (hu α) c).symm))⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun α => of_nnreal_lem_141 (hγ α) (hγ' α), (prod γ γ' hγ hγ').2.2⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨β, hβ, rfl⟩
    have hs : ∀ α, aux_sym_5666 p ((γ + γ') α) := fun α => of_nnreal_lem_141 (hγ α) (hγ' α)
    rw [(prod γ γ' hγ hγ').2.2, (prod β _ hβ hs).2.1, (prod β γ hβ hγ).2.1, (prod β γ' hβ hγ').2.1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [D.aux_sym_4277 (hβ α) (hs α) (hu α), D.aux_sym_4277 (hβ α) (hγ α) (hu α),
      D.aux_sym_4277 (hβ α) (hγ' α) (hu α), ← integral_add
        (aux_sym_75 hsupp (hβ α) (hγ α)) (aux_sym_75 hsupp (hβ α) (hγ' α))]
    exact integral_congr_ae
      (.of_forall fun μ => by simp only [Pi.add_apply, NNReal.coe_add, mul_add])
  · intro γ α hγ
    refine ⟨fun β => if β = α then γ else 0, fun β => by dsimp only; split_ifs; exacts [hγ, aux_lem_25878], ?_⟩
    simp only [S]
    rw [eq_of_finset_lem_228 (Finset.mem_univ α) fun β h => by simp [h, D.aux_sym_256 (hu β)]]
    simp
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, fun g hg => (aux_eq_lem_13789 {g | aux_decl_574 g (fun ω α => E α ω) =
      fun ω α => E α ω}).1.aux_sym_4518 (fun α _ g hg => aux_sym_34.mono (aux_sym_9578 D (hγ α) (hu α))
        (fun ω ω' h => congrFun h α) g hg) g hg⟩

private theorem eq_of_finsupp_lem {n : ℕ} {φ : AuxNs781 p} (hn : ∀ l, n ≤ l → φ (Finsupp.single l 1) = 0)
    (h₀ : φ ≠ 0) : ∃ d, aux_sym_5910 p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 := by
    by_contra! h
    exact h₀ (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (by simpa using h a))
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, fun k hk => Finset.mem_range.2 ?_, by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hl]⟩
  rw [show k = l by simpa using Finsupp.support_single_subset (Finsupp.support_smul hk)]
  exact not_le.1 fun h => hl (hn l h)

private theorem sum_eq_lem_292 {n : ℕ} (φ : AuxNs781 p) {d : auxDef_270 p} (hd : aux_sym_5910 p n d) :
    φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => d l * φ (Finsupp.single l 1)) n]
  conv_lhs => rw [← Finsupp.sum_single d]
  rw [map_finsuppSum, Finsupp.sum_of_support_subset d hd _ (by simp)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show Finsupp.single l (d l) = d l • Finsupp.single l 1 by simp, map_smul, smul_eq_mul]

private theorem eq_of_nnreal_lem_208 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
    {ϱ : ℝ≥0} (hle : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ)
    (hd : φ d = 1) : B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  set r : ℝ → ℝ≥0 := (fun _ => ϱ) - γ with h_step_7004
  have hr : aux_sym_5666 p r := (aux_sym_5666.const ϱ).aux_sym_60 hγ.1
  have hs : aux_sym_5666 p (γ + r) := hγ.add hr
  have hc : aux_sym_5666 p (ϱ • (1 : ℝ → ℝ≥0)) := aux_sym_2444.aux_lem_24873.smul ϱ
  have h : (fun μ => ((γ + r) μ : ℝ)) =ᵐ[B.m] fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ) := by
    filter_upwards [(ae_iff.2 B.aux_eq_zero_lem_292 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p)] with μ hμ
    simp [h_step_7004, add_tsub_cancel_of_le (hle μ hμ)]
  have hH : B.H (γ + r) φ = B.H (ϱ • 1) φ := by
    have e1 := integral_congr_ae (h.mul h)
    have e2 := integral_congr_ae (h.mul (EventuallyEq.refl _ fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ)))
    simp only [Pi.mul_apply] at e1 e2
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, B.aux_eq_lem_5502 hs hs hφ, B.aux_eq_lem_5502 hc hc hφ, B.aux_eq_lem_5502 hs hc hφ]
    linarith
  obtain ⟨K, hK, hmem, -⟩ := B.aux_lem_3432 (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ)
    (fun _ _ => by simp [hd])
  have h_step_19063 : B.F r d ⊞₂ B.H r φ = 0 := B.aux_sym_2786 hr hφ (by rw [hd]; exact one_ne_zero)
  rw [← B.aux_sym_6056 aux_sym_2444.aux_lem_24873 ϱ hφ, ← hH, B.aux_lem_2651 hγ hr hφ,
    hK.aux_lem_58 (hmem γ () hγ).2 (hmem r () hr).2 (hmem r () hr).1, aux_sym_7494 (B.H r φ), h_step_19063, aux_sym_4274]

private theorem zmod_finsupp_eq_zero_of_finset_lem {n : ℕ} {E : Fin n → aux_sym_1797 → ZMod p} (φ : AuxNs781 p)
    {Z : aux_sym_1797 → hyp (Finset.range n) φ → ZMod p} (aux_sym_5944 : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) :
    aux_sym_9505 W Z = aux_sym_9505 W fun ω (a : {a : Fin n → ZMod p // ∑ α, a α * φ (Finsupp.single α 1) = 0}) =>
      ∑ α, a.1 α * E α ω := by
  refine aux_eq_lem_12077 (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun a => ?_)
  · rw [aux_sym_5944, aux_sym_5944]
    exact congrFun h ⟨fun α => d.1 α, (sum_eq_lem_292 φ d.2.1).symm.trans d.2.2⟩
  · set v : auxDef_270 p := aux_sym_317 Fin.valEmbedding a.1 with aux_sym_6589
    have h_step_40667 : ∀ α : Fin n, v α = a.1 α := fun α => by
      simp [aux_sym_6589, aux_sym_317, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have h_step_35454 : aux_sym_5910 p n v := fun l hl => by
      rw [aux_sym_6589, aux_sym_317, Fintype.linearCombination_apply] at hl
      obtain ⟨α, -, hα⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hl)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hα))]
      exact Finset.mem_range.2 α.2
    simpa only [aux_sym_5944, h_step_40667] using
      congrFun h ⟨v, h_step_35454, by rw [sum_eq_lem_292 φ h_step_35454]; simpa only [h_step_40667] using a.2⟩

theorem zmod_finsupp_ne_zero_lem {n : ℕ} {B : aux_sym_788} {E : Fin n → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : AuxNs857 p W.M, B'.m = D.m ∧
      (∀ γ (d : auxDef_270 p), aux_sym_5666 p γ → d ≠ 0 → aux_sym_5910 p n d → B'.F γ d = D.aux_sym_2265 γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : AuxNs781 p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        aux_sym_9505 W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.aux_sym_191 W) ∧
      ∀ γ (φ : AuxNs781 p), aux_sym_5666 p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        AuxNs3846 (B'.H γ φ) ∧ B.aux_sym_7508 (B'.H γ φ) := by
  obtain ⟨g, hg, hneg⟩ := aux_lem_12999 (W := W) (.refl ℕ) hE hB
  set B' := (D.B (.refl ℕ)).move g with hB'
  have hF : ∀ γ (d : auxDef_270 p), aux_sym_5666 p γ → d ≠ 0 → aux_sym_5910 p n d →
      B'.F γ d = D.aux_sym_2265 γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hdn => by
    rw [hB', AuxNs857.aux_eq_lem_14042, D.link _ γ d hγ hd, D.eqv γ hγ g _ (aux_lem_22160 hd), hg d hdn]
  have hH : ∀ φ : AuxNs781 p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
      aux_sym_9505 W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) =>
        ∑ α, d.1 α * E α ω) ⊞₂ B.aux_sym_191 W := fun φ hn h₀ => by
    rw [hB', AuxNs857.aux_eq_lem_5096, show (D.B (.refl ℕ)).H 1 φ = finsetDef_401 W (.refl ℕ) (Finset.range n) φ from
      D.finsupp_fld _ φ n hn h₀, eq_of_finset_lem_301, hneg]
    exact congrArg (· ⊞₂ B.aux_sym_191 W) (zmod_finsupp_eq_zero_of_finset_lem φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  have h_step_18435 : ∀ {Γ : Type} {Z : aux_sym_1797 → Γ}, auxDef_10189 Z (fun ω α => E α ω) → B.auxDef_12924 Z := fun h =>
    hB.ge.trans (aux_le_lem_491 h)
  have aux_sym_8385 : ∀ (c : Fin n → ZMod p), auxDef_10189 (fun ω => ∑ α, c α * E α ω) (fun ω α => E α ω) :=
    fun c ω ω' h => Finset.sum_congr rfl fun α _ => by rw [show E α ω = E α ω' from congrFun h α]
  refine ⟨B', D.aux_sym_5494 _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [hB', AuxNs857.aux_eq_lem_5096]
    refine AuxNs3846.g (fun y hy => (aux_sym_876 _ _).trans_le ?_) g
    exact ((AuxNs857.AuxNs3975.aux_sym_8338 (aux_lem_27613 D hy) hγ).2.1 φ ((finset_finsupp_iff_lem.2 hn).of_finset_lem_238 h₀)).le
  · obtain ⟨ϱ, h_step_2350⟩ := hγ.2
    obtain ⟨d, h_step_8017, aux_sym_1538⟩ := eq_of_finsupp_lem hn h₀
    have aux_sym_6653 : d ≠ 0 := by rintro rfl; simp at aux_sym_1538
    have hr : aux_sym_5666 p ((fun _ => ϱ) - γ) := (aux_sym_5666.const ϱ).aux_sym_60 hγ.1
    rw [eq_of_nnreal_lem_208 B' hγ (fun μ hμ => h_step_2350 ⟨μ, hμ, rfl⟩) ((finset_finsupp_iff_lem.2 hn).of_finset_lem_238 h₀) aux_sym_1538, hH φ hn h₀,
      hF _ d hr aux_sym_6653 h_step_8017]
    have hcone := (aux_sym_6925 (X := W.M.F) B).1
    refine hcone.box _ (hcone.smul ϱ _ (hcone.box _ ?_ _ B.aux_lem_7423.2)) _ ?_
    · exact (aux_sym_9660 (hE.1.aux_decl_1006 fun ω ω' h => funext fun a => aux_sym_8385 a.1 ω ω' h)).on
        (h_step_18435 fun ω ω' h => funext fun a => aux_sym_8385 a.1 ω ω' h)
    · exact ((D.eqv _ hr).aux_sym_35 (hg d h_step_8017 ▸ (aux_lem_22160 aux_sym_6653).aux_decl_574 g)).on (h_step_18435 (aux_sym_8385 fun α => d α))

theorem of_zmod_finset_lem_4 {Δ : Type} {Z : aux_sym_1797 → Δ} (he : AuxNs2909 (aux_sym_352 e e')) (aux_sym_5944 : Indep (aux_sym_352 e e') Z) {γ} (hγ : aux_sym_5666 p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) (s) :
    aux_sym_312 p N (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v) ⊞₂ y v) s =
      aux_sym_312 p N (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v)) s ⊞₂ aux_sym_312 p N y s := by
  obtain ⟨I, hI⟩ := aux_sym_5944.2.1
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (aux_sym_2444.eventually_lem_23 (Function.Embedding.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have hι : ∀ l, aux_sym_225 p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have hsupp : ∀ n ∈ ({0, 1} : Finset ℕ), (aux_sym_1256.e p n).support ⊆ {0, 1} := fun n hn =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hn)
  have h_step_32633 : DependsOn (aux_sym_352 (aux_sym_198 p ι (aux_sym_1256.e p 0)) (aux_sym_198 p ι (aux_sym_1256.e p 1)))
      (aux_sym_2444.aux_decl_51 p ι {0, 1} : Set aux_sym_247) := by
    simpa using aux_lem_1273 (aux_sym_2444.of_finset_lem_188 (ι := ι) (hsupp 0 (by simp)))
      (aux_sym_2444.of_finset_lem_188 (ι := ι) (hsupp 1 (by simp)))
  have h_step_54295 := of_finset_lem_76 h_step_32633 hI (aux_sym_2444.of_finset_lem_251 fun l _ => hι l)
  have h_step_16059 := aux_sym_2444.aux_lem_10183 (ι := ι) (aux_sym_2444.lin_indep_zmod_lem_2 (p := p))
  have h_step_25479 : AuxNs2429 (aux_sym_352 (aux_sym_352 (aux_sym_198 p ι (aux_sym_1256.e p 0)) (aux_sym_198 p ι (aux_sym_1256.e p 1))) Z) (aux_sym_352 (aux_sym_352 e e') Z) := by
    rintro ⟨a, z⟩
    simp only [Prod.mk.injEq]
    rw [h_step_54295.2.2 a z, aux_sym_5944.2.2 a z, h_step_16059.2 a, he.2 a]
  obtain ⟨g, hg, h_step_25692⟩ := aux_sym_1069.aux_lem_2523 (aux_lem_21046 h_step_16059.1 aux_sym_5944.2.1)
    (aux_lem_21046 he.1 aux_sym_5944.2.1) h_step_25479
  have hF : ∀ v, ((D.B ι).move g).F γ (zmodDef_303 p (aux_sym_1256.e p 0) (aux_sym_1256.e p 1) v) = D.aux_sym_2265 γ (aux_sym_4010 e e' v) := fun v => by
    rw [AuxNs857.aux_eq_lem_14042, D.link ι γ _ hγ (ne_zero_of_zmod_lem_5 v),
      D.eqv γ hγ g _ (aux_sym_2444.aux_lem_22160 (ne_zero_of_zmod_lem_5 v)), eq_of_zmod_lem_282]
    congr 1
    funext ω
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrFun hg ω)
    cases v <;> simp_all [aux_sym_4010]
  have aux_sym_4773 : ∀ v ∈ N, ((D.B ι).move g).AuxNs3975 (y v) := fun v aux_sym_6589 d φ hφ hd => by
    rw [AuxNs857.aux_eq_lem_14042, AuxNs857.aux_eq_lem_5096, ← hy v aux_sym_6589 g h_step_25692]
    exact aux_lem_9745 g (of_finset_lem_315 D hι (aux_lem_6013 hI (hy v aux_sym_6589)) d φ hφ hd)
  simpa only [hF] using (AuxNs857.of_zmod_finset_lem_4 ((D.B ι).move g) aux_sym_2444.lin_indep_zmod_lem_2 hγ N y aux_sym_4773 s).1

end AuxNs413

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
