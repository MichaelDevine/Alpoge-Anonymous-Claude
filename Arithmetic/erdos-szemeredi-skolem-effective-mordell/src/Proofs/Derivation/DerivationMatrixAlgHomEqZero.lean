module
public import Proofs.Finset.FinsetCoeffSum2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open AuxNs3019.AuxNs6255 Finset

namespace AuxNs1419

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P)

theorem alg_hom_eq_zero_lem_29 (l : ι) (j : 𝓑.AuxNs73) (f : K) :
    Y.pd (.inr l) (algebraMap P.L Y.E (P.x (.inl j) f)) = 0 := by
  rw [Y.alg_hom_fld_35, P.fld_2950]
  simp

theorem aux_eq_zero_lem_369 (l : ι) (j : 𝓑.AuxNs73) : Y.pd (.inr l) (Y.kernel (.inl j)) = 0 := by
  have hnum : Y.pd (.inr l) (∑ l', P.x (.inl j) (𝓑.dual l') • Y.y (𝓑.ω l')) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun l' _ => ?_
    rw [Algebra.smul_def, Derivation.leibniz, Y.fld_897, alg_hom_eq_zero_lem_29, smul_zero, smul_zero, add_zero]
  have hden : Y.pd (.inr l) (Y.aux_sym_350 (.inl j)) = 0 := by
    rw [AuxNs447.aux_sym_350, map_sub, Y.fld_897, alg_hom_eq_zero_lem_29, sub_zero]
  rw [AuxNs447.kernel, Derivation.leibniz_div, hnum, hden, smul_zero, smul_zero, sub_zero, smul_zero]

theorem aux_lem_10219 (p : 𝓑.AuxNs73 ⊕ ι) (c : P.L) (f : Y.E) :
    Y.pd p (c • f) = c • Y.pd p f + P.pd p c • f := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.alg_hom_fld_35]
  simp only [smul_eq_mul, Algebra.smul_def]
  ring

theorem aux_eq_lem_3423 (l : ι) (j : 𝓑.AuxNs73) (n : ℕ) (c : P.L) :
    (Y.pd (.inr l))^[n] (c • Y.kernel (.inl j)) = (P.pd (.inr l))^[n] c • Y.kernel (.inl j) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, aux_lem_10219, aux_eq_zero_lem_369, smul_zero, zero_add, ih]

theorem sum_eq_of_finset_lem_31 {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) {α : Type} (s : Finset α) (f : α → A) :
    (⇑g)^[n] (∑ a ∈ s, f a) = ∑ a ∈ s, (⇑g)^[n] (f a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sum, ih]

theorem aux_eq_lem_7277 {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) (a b : A) :
    (⇑g)^[n] (a - b) = (⇑g)^[n] a - (⇑g)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sub, ih]

theorem aux_sym_6068 (l : ι) (n : ℕ) : Y.aux_sym_308 l n = ((n.factorial : ℚ)⁻¹) •
    ((Y.pd (.inr l))^[n] (Y.kernel (.inr l)) -
      ∑ j, (P.pd (.inr l))^[n] (auxDef_189 P l j) • Y.kernel (.inl j)) := by
  have h := aux_eq_lem_7277 (Y.pd (.inr l)) n (Y.kernel (.inr l))
    (∑ j, auxDef_189 P l j • Y.kernel (.inl j))
  have hs := sum_eq_of_finset_lem_31 (Y.pd (.inr l)) n Finset.univ
    (fun j => auxDef_189 P l j • Y.kernel (.inl j))
  rw [AuxNs447.aux_sym_308, h, hs]
  simp only [aux_eq_lem_3423]

variable {Y} {e : ℕ} (Φ : aux_sym_2892 Y e)

theorem aux_eq_lem_6902 {f : Y.E} (hf : f ∈ Φ.O) : Φ.aux_decl_420 f = Φ.mat ⟨f, hf⟩ := by
  simp [aux_sym_2892.aux_decl_420, hf]

theorem aux_mem_lem_1841 (p : 𝓑.AuxNs73 ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) : (Y.pd p)^[n] f ∈ Φ.O := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (Φ.aux_sym_940 p f hf)

theorem aux_eq_lem_8457 (p : 𝓑.AuxNs73 ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) :
    Φ.aux_decl_420 ((Y.pd p)^[n] f) = (Φ.aux_decl_420 f).map (P.pd p)^[n] := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : Φ.mat ⟨Y.pd p f, Φ.aux_sym_940 p f hf⟩ = (Φ.mat ⟨f, hf⟩).map (P.pd p) := Φ.fld_2041 p ⟨f, hf⟩
    rw [Function.iterate_succ_apply, ih (Φ.aux_sym_940 p f hf), aux_eq_lem_6902 Φ (Φ.aux_sym_940 p f hf), aux_eq_lem_6902 Φ hf, h,
      Matrix.map_map]
    rfl

theorem aux_eq_lem_10028 {f g : Y.E} (hf : f ∈ Φ.O) (hg : g ∈ Φ.O) : Φ.aux_decl_420 (f - g) = Φ.aux_decl_420 f - Φ.aux_decl_420 g := by
  rw [aux_eq_lem_6902 Φ (sub_mem hf hg), aux_eq_lem_6902 Φ hf, aux_eq_lem_6902 Φ hg, ← map_sub]
  rfl

theorem aux_eq_lem_6300 (c : P.L) {f : Y.E} (hf : f ∈ Φ.O) : Φ.aux_decl_420 (c • f) = c • Φ.aux_decl_420 f := by
  rw [aux_eq_lem_6902 Φ (Subalgebra.smul_mem _ hf c), aux_eq_lem_6902 Φ hf, ← map_smul]
  rfl

theorem sum_eq_of_finset_lem_163 {α : Type} (s : Finset α) (f : α → Y.E) (hf : ∀ a, f a ∈ Φ.O) :
    Φ.aux_decl_420 (∑ a ∈ s, f a) = ∑ a ∈ s, Φ.aux_decl_420 (f a) := by
  have h : (⟨∑ a ∈ s, f a, Subalgebra.sum_mem _ fun a _ => hf a⟩ : Φ.O) = ∑ a ∈ s, ⟨f a, hf a⟩ := by
    ext
    simp
  rw [aux_eq_lem_6902 Φ (Subalgebra.sum_mem _ fun a _ => hf a), h, map_sum]
  simp only [aux_eq_lem_6902 Φ (hf _)]

end AuxNs1419

open AuxNs1419 in
theorem aux_lem_12140 : AuxNs1419 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e Φ l n
  have hK := Φ.fld_1873
  have hsum : ∀ j, (P.pd (.inr l))^[n] (auxDef_189 P l j) • Y.kernel (.inl j) ∈ Φ.O :=
    fun j => Subalgebra.smul_mem _ (hK _) _
  rw [aux_sym_6068, ← Rat.cast_smul_eq_qsmul P.L, ← Rat.cast_smul_eq_qsmul P.L,
    aux_eq_lem_6300 Φ _ (sub_mem (aux_mem_lem_1841 Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j)),
    aux_eq_lem_10028 Φ (aux_mem_lem_1841 Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j),
    aux_eq_lem_8457 Φ _ n (hK _), sum_eq_of_finset_lem_163 Φ _ _ hsum]
  simp only [aux_eq_lem_6300 Φ _ (hK _)]

end aux_sym_5167.aux_sym_9420
