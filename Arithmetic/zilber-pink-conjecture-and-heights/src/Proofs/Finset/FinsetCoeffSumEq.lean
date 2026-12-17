import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_5167.E.AuxStruct286 (AuxNs163)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs4971
variable {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n)

theorem aux_eq_lem_12734 (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [aux_sym_190.row, K.fld_1778]

theorem aux_eq_lem_7869 {σ : Type} [DecidableEq σ] [AuxNs75 σ] (α γ : σ) :
    K.aux_sym_6674 σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [aux_sym_190.aux_sym_6674]
  split_ifs <;> simp [aux_eq_lem_12734]

theorem sum_eq_lem_599 {σ : Type} [Fintype σ] [DecidableEq σ] [AuxNs75 σ] (α : σ) (v : σ × K.C → ℤ) :
    aux_sym_198 (K.aux_sym_6674 σ) α v = ∑ I, K.row (AuxNs75.int α) I * (v (α, I) : A.AuxStruct4) := by
  simp only [aux_sym_198, aux_sym_190.aux_sym_6674, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem aux_eq_lem_713 {σ : Type} [Fintype σ] [DecidableEq σ] [AuxNs75 σ] {α : σ}
    (h : AuxNs75.int α = true) (v : σ × K.C → ℤ) : aux_sym_198 (K.aux_sym_6674 σ) α v = v (α, ∅) := by
  simp [sum_eq_lem_599, aux_sym_190.row, h]

theorem sum_eq_lem_931 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    aux_sym_198 (auxDef_653 top bot e w) α v = aux_sym_198 w α v + ∑ β with top β = α, e β * aux_sym_198 w (bot β) v := by
  simp only [aux_sym_198, auxDef_653, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem eq_of_finset_lem_188 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : finsetSumDef_120 top bot c v l = v l := by
  simp [finsetSumDef_120, h]

theorem eq_of_finset_lem_183 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    finsetSumDef_120 top bot c' (finsetSumDef_120 top bot c v) = finsetSumDef_120 top bot (c + c') v := by
  funext l
  simp only [finsetSumDef_120, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem eq_of_finset_lem_30 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : finsetSumDef_120 top bot 0 v = v := by
  funext l
  simp [finsetSumDef_120]

theorem of_finset_lem_391 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : AuxNs3403 (finsetSumDef_120 top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨finsetSumDef_120 top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [finsetSumDef_120, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [eq_of_finset_lem_183 h, neg_add_cancel, eq_of_finset_lem_30]

theorem aux_ne_lem_5 {σ B : Type} [AuxNs75 σ] {top bot : B → σ}
    (hk : ∀ β, AuxNs75.int (top β) = false ∧ AuxNs75.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [AuxNs75 σ] {B : Type} [Fintype B]

theorem sum_eq_lem_369 {top bot : B → σ}
    (hk : ∀ β, AuxNs75.int (top β) = false ∧ AuxNs75.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : aux_sym_198 (K.aux_sym_6674 σ) α (finsetSumDef_120 top bot c v) =
      aux_sym_198 (K.aux_sym_6674 σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.AuxStruct4) := by
  rw [sum_eq_lem_599, sum_eq_lem_599]
  simp only [finsetSumDef_120, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [aux_sym_190.val, Finset.sum_mul, aux_sym_190.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem aux_lem_18029 {top bot : B → σ}
    (hk : ∀ β, AuxNs75.int (top β) = false ∧ AuxNs75.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.AuxStruct4) : aux_sym_7624 (finsetSumDef_120 top bot c) (auxDef_653 top bot e (K.aux_sym_6674 σ))
      (auxDef_653 top bot (fun β => e β + K.val (c β)) (K.aux_sym_6674 σ)) := by
  refine ⟨of_finset_lem_391 (aux_ne_lem_5 hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), aux_sym_198 (K.aux_sym_6674 σ) (bot β) u = u (bot β, ∅) :=
    fun β u => aux_eq_lem_713 K (hk β).2 u
  have hs : ∀ β, finsetSumDef_120 top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    eq_of_finset_lem_188 top bot c v fun β' => aux_ne_lem_5 hk β' β
  rw [sum_eq_lem_931, sum_eq_lem_931, sum_eq_lem_369 K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [AuxNs75 σ] in
theorem of_coeff_sum_lem {𝒜 : Type} (P : A.aux_sym_7730) (w : σ → 𝒜 → A.AuxStruct4)
    (h : ∀ g : σ → aux_sym_4249.aux_sym_1256.aux_sym_7932 P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    AuxNs6901 P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem aux_lem_29548 {σ : Type} [Finite σ] [DecidableEq σ] [AuxNs75 σ] {top bot : B → σ}
    (hk : ∀ β, AuxNs75.int (top β) = false ∧ AuxNs75.int (bot β) = true) (e : B → A.AuxStruct4) (P : A.aux_sym_7730) :
    AuxNs6901 P (auxDef_653 top bot e (K.aux_sym_6674 σ)) := by
  have hbot : ∀ (β : B) (γ : σ), AuxNs75.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), AuxNs75.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine of_coeff_sum_lem P _ fun g hg => ?_
  have h1 : ∀ γ, AuxNs75.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [auxDef_653, aux_eq_lem_7869, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : AuxNs75.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [auxDef_653, aux_eq_lem_7869, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : AuxNs75.int α
    · simp [h1 α hα']
    · simp [auxDef_653, aux_eq_lem_7869, Ne.symm hα, htop _ α hα']
  · simp

theorem aux_lem_1188 : AuxStruct280 K σ where
  frame P := by
    refine of_coeff_sum_lem P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [aux_eq_lem_7869, Ne.symm hα]) (by simp)] at this
    simpa [aux_eq_lem_7869] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change aux_sym_198 (K.aux_sym_6674 σ) (f β) v = _
    rw [sum_eq_lem_599, sum_eq_lem_599, hk]
    rfl
  add α γ u aux_sym_8036 hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨aux_sym_805 (auxDef_2226 α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [aux_sym_805, auxDef_2226, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [aux_sym_805, auxDef_2226, Function.update_apply, aux_sym_8036.symm]
      · simp [aux_sym_805, auxDef_2226, Function.update_apply, h1]
    · simp only [sum_eq_lem_931, sum_eq_lem_599]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, aux_sym_805, auxDef_2226,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [aux_sym_805, auxDef_2226, hβ, Ne.symm hβ]
  aux_sym_4519 top bot c hsep := by
    refine ⟨fun v => ?_, of_finset_lem_391 (fun β β' => hsep.2 β β') c, fun hk e => aux_lem_18029 K hk c e⟩
    rw [eq_of_finset_lem_183 (fun β β' => hsep.2 β β'), add_neg_cancel, eq_of_finset_lem_30]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem aux_eq_lem_7339 (z : ι → K.C → ℤ) : auxDef_5215 K dep z = auxDef_653 (fun β : aux_sym_788 dep => ((β, false) : AuxStruct196 dep))
    (fun β => (β, true)) (fun β => K.val (z (aux_sym_5167.G.aux_sym_788.aux_sym_73 β))) (K.aux_sym_6674 (AuxStruct196 dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [auxDef_5215, aux_sym_5167.G.aux_sym_53, auxDef_653]

theorem aux_lem_530 (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [aux_sym_190.val, add_mul, Finset.sum_add_distrib]

end AuxNs4971

open AuxNs4971 in
theorem aux_lem_28069 : auxDef_11404 := by
  intro A n K
  refine ⟨fun σ _ _ _ => aux_lem_1188 K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : aux_sym_788 dep, AuxNs75.int (((β, false) : AuxStruct196 dep)) = false ∧
      AuxNs75.int (((β, true) : AuxStruct196 dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := aux_ne_lem_5 hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, aux_eq_lem_7339 K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [auxDef_5215, aux_sym_5167.G.aux_sym_53, aux_sym_190.val]
  · funext v l
    simp [auxDef_1630, finsetSumDef_120]
  · simp only [auxDef_1630]
    rw [eq_of_finset_lem_183 hsep]
    have h0 : ((fun β : aux_sym_788 dep => z (aux_sym_5167.G.aux_sym_788.aux_sym_73 β)) + fun β => (-z) (aux_sym_5167.G.aux_sym_788.aux_sym_73 β)) = 0 := by
      funext β I
      simp
    rw [h0, eq_of_finset_lem_30]
  · have he : (fun β : aux_sym_788 dep => K.val ((z' + z) (aux_sym_5167.G.aux_sym_788.aux_sym_73 β))) =
        fun β => K.val (z' (aux_sym_5167.G.aux_sym_788.aux_sym_73 β)) + K.val (z (aux_sym_5167.G.aux_sym_788.aux_sym_73 β)) := by
      funext β
      rw [Pi.add_apply, aux_lem_530]
    rw [aux_eq_lem_7339, aux_eq_lem_7339, he]
    exact aux_lem_18029 K hk _ _
  · rw [aux_eq_lem_7339]
    exact aux_lem_29548 K hk _ P

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
