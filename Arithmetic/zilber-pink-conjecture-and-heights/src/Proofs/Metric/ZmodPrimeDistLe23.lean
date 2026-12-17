module

public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Measure.MeasureZmodPrime181
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasurableMeasureIntegral123
import Proofs.Measure.MeasureMatrixRingHom5
import Proofs.Measure.MeasureTendstoNhdsEqZero3
import Proofs.Finset.NnrealFinsetCardEq5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10033 aux_sym_9833.Cone

open Classical in
private theorem le_of_finset_lem {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) {v : OnePoint (ZMod p)} (aux_sym_6589 : v ∉ N) (u : M.F) (r : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N z r) ^ 2 + 2 * AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) u (aux_sym_8794 N z) ≤
      aux_sym_2804 (aux_sym_312 p (insert v N) (Function.update z v u) r) ^ 2 := by
  have H := of_zmod_lem_193 N z
  have H' := of_zmod_lem_193 (insert v N) (Function.update z v u)
  have hs := H'.aux_sym_9212 H.fin
  have hsum : ∑ w ∈ insert v N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p w) (Function.update z v u w) (aux_sym_8794 N z) =
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) u (aux_sym_8794 N z) + ∑ w ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p w) (z w) (aux_sym_8794 N z) := by
    have h_step_12352 : ∑ w ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p w) (Function.update z v u w) (aux_sym_8794 N z) =
        ∑ w ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p w) (z w) (aux_sym_8794 N z) :=
      Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw aux_sym_6589)]
    rw [Finset.sum_insert aux_sym_6589, Function.update_self, h_step_12352]
  have he := H.eq
  unfold AuxNs4528.AuxNs6552 at hs he
  rw [Finset.sum_map] at hs he
  simp only [AuxNs5099.eq_of_zmod_lem_284] at hs he
  rw [hsum] at hs
  have h1 : aux_sym_2804 (aux_sym_312 p N z r) = aux_sym_2804 (aux_sym_8794 N z) := by rw [← eq_of_zmod_lem_134 N z r, AuxNs4528.aux_eq_lem_8989]
  have h2 : aux_sym_2804 (aux_sym_312 p (insert v N) (Function.update z v u) r) =
      aux_sym_2804 (aux_sym_8794 (insert v N) (Function.update z v u)) := by
    rw [← eq_of_zmod_lem_134 _ _ r, AuxNs4528.aux_eq_lem_8989]
  rw [h1, h2]
  nlinarith [sq_nonneg (dist (aux_sym_8794 N z) (aux_sym_8794 (insert v N) (Function.update z v u)))]

private theorem eq_of_zmod_prime_lem_22 {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : Finset (OnePoint (ZMod p)))
    {z z' : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ N, z v = z' v) : aux_sym_8794 N z = aux_sym_8794 N z' := by
  have hd := (of_zmod_lem_193 N z).aux_le_lem_87 (of_zmod_lem_193 N z')
  rw [Finset.sum_map] at hd
  simp only [AuxNs5099.eq_of_zmod_lem_284] at hd
  rw [Finset.sum_eq_zero fun v aux_sym_6589 => by rw [h v aux_sym_6589, dist_self]] at hd
  exact dist_le_zero.1 hd

private theorem of_zmod_lem_68 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    AuxNs2909 fun ω α => zmodDef_11 E i j c α ω := by
  let g : (σ → ZMod (p ^ n)) →+ (σ → ZMod (p ^ n)) :=
    { toFun := fun y => Function.update y i (y i + c * y j)
      map_zero' := by
        funext α
        by_cases h : α = i <;> simp [h]
      map_add' := fun y y' => by
        funext α
        by_cases h : α = i <;> (simp [h]; try ring) }
  have hg : Function.Surjective g := fun y => ⟨Function.update y i (y i - c * y j), by
    funext α
    by_cases h : α = i
    · subst h
      simp [g, Function.update_of_ne hij.symm]
    · simp [g, Function.update_of_ne h]⟩
  have h := hE.comp (aux_lem_30302 g hg)
  convert h using 1
  funext ω α
  by_cases h' : α = i
  · subst h'
    simp [zmodDef_11, g]
  · simp [zmodDef_11, g, Function.update_of_ne h']

private theorem of_zmod_prime_lem_7 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) :
    AuxNs2909 (aux_sym_352 (E i) (E j)) :=
  hE.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) i).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) j)) fun q =>
      ⟨Function.update (fun _ => q.2) i q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hij.symm])⟩)

private theorem zmod_of_nnreal_lem_5 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {i j : σ}
    {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, AuxNs5949 n (b α)) (hij : i ≠ j) {E : σ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) (x : ZMod p) :
    auxDef_1360 (zmodNnrealDef_33 S n b E i j) (x : OnePoint (ZMod p)) =
      zmodNnrealDef_14 S n (b i) (b j) (E i) (E j) (x : OnePoint (ZMod p)) ⊞₂
        aux_decl_413 S n (fun α : {α // ¬(α = i ∨ α = j)} => b α.1) (fun ω α => E α.1 ω) := by
  set c : ZMod (p ^ n) := ((x.val : ℤ) : ZMod (p ^ n)) with hc
  have hF := of_zmod_lem_68 hE hij c
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun α ω => zmodDef_11 E i j c α ω) hF
  set u : σ → W.M.F := fun α => zmodPrimeNnrealDef_6 S n (b α) fun ω => zmodDef_11 E i j c α ω with h_step_24134
  have hu : ∀ α, u α ∈ ℒ := fun α => hmem α _ (aux_sym_6999 S (hb α))
  let P : σ → Prop := fun α => ¬(α = i ∨ α = j)
  have huniv : (Finset.univ : Finset σ) =
      insert i (insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P))) := by
    ext α
    by_cases h1 : α = i <;> by_cases h2 : α = j <;> simp [P, h1, h2]
  have hj : j ∉ (Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P) := by simp [P]
  have hi : i ∉ insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P)) := by
    simp [P, hij]
  have aux_sym_9320 : auxDef_1360 (zmodNnrealDef_33 S n b E i j) (x : OnePoint (ZMod p)) = aux_sym_4518 Finset.univ u := rfl
  have hui : u i = zmodPrimeNnrealDef_6 S n (b i) (aux_sym_4010 (E i) (E j) (x : OnePoint (ZMod p))) := by
    have : (fun ω => zmodDef_11 E i j c i ω) = aux_sym_4010 (E i) (E j) (x : OnePoint (ZMod p)) := by
      funext ω
      simp [zmodDef_11, aux_sym_4010, c]
    simp only [u, this]
  have h_step_32457 : u j = zmodPrimeNnrealDef_6 S n (b j) (E j) := by
    simp only [u, zmodDef_11, Function.update_of_ne hij.symm]
  have aux_sym_9599 : (fun a : {α // P α} => u ((Function.Embedding.subtype P) a)) = fun a : {α // P α} => zmodPrimeNnrealDef_6 S n (b a.1) fun ω => E a.1 ω := by
    funext a
    have ha : a.1 ≠ i := fun h => a.2 (Or.inl h)
    simp only [Function.Embedding.subtype_apply, u, zmodDef_11, Function.update_of_ne ha]
  rw [aux_sym_9320, huniv, eq_of_finset_lem_289 h_step_50765 hi (fun α _ => hu α), eq_of_finset_lem_289 h_step_50765 hj (fun α _ => hu α),
    h_step_50765.eq_of_finset_lem_98 _ (fun α _ => hu _), ← h_step_50765.aux_lem_58 (hu i) (hu j) (h_step_50765.aux_mem_lem_868 fun α _ => hu _), aux_sym_9599, hui, h_step_32457]
  rfl


variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (i j : σ)
  (b : σ → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

open Classical in
theorem finset_card_le_of_zmod_lem_3 (hW : auxDef_5356) (hij : i ≠ j) (hb : ∀ α, AuxNs5949 n (b α))
    (hint : ∀ m, ∀ μ ∈ aux_decl_165 p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hd : ∀ m, ∀ μ ∈ aux_decl_165 p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ))
    (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (E : σ → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs2909 fun ω α => E α ω)
    {v : OnePoint (ZMod p)} (aux_sym_6589 : v ∉ N) {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 (E i) (E j) v L L')
    {Δ' : Type} {Z' : aux_sym_1797 → Δ'} (hZ' : Indep L Z') (A : Finset σ) (h_step_51209 : i ∉ A) (h_step_7165 : j ∉ A)
    (hA : ∀ α ∈ A, ∃ (Δ : Type) (h_step_26764 : aux_sym_1797 → Δ), Indep (E α) h_step_26764 ∧ auxDef_10189 (aux_sym_352 L Z') (aux_sym_352 (E α) h_step_26764) ∧
      auxDef_10189 (aux_sym_352 (E α) h_step_26764) (aux_sym_352 L Z'))
    (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (auxDef_1360 (zmodNnrealDef_33 S n b E i j)) r) ^ 2 +
            2 * (t * aux_sym_127 p n (zmodNnrealFinsetDef_26 N (fun _ => b i) fun _ => b j) +
              ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => b i) - fun _ => b j) m))
                (aux_sym_9833.aux_sym_23 p fun μ => min t μ.toNNReal) +
              N.card * t * ∑ α ∈ A, aux_sym_127 p n (b α) -
              3 * t * zmodPrimeNnrealDef_3 p n N (fun _ => b i) (fun _ => b j) / (N.card - 2)) ≤
      aux_sym_2804 (aux_sym_312 p (insert v N) (Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E i j)) v
        (t • aux_sym_9505 W (aux_sym_352 L Z'))) r) ^ 2 := by
  classical
  set P : σ → Prop := fun α => ¬(α = i ∨ α = j) with hP
  set aux_sym_5085 : aux_sym_1797 → {α // P α} → ZMod (p ^ n) := fun ω α => E α.1 ω with h_step_28710
  set y₀ : W.M.F := aux_decl_413 S n (fun α : {α // P α} => b α.1) aux_sym_5085 with h_step_51035
  have h_step_2549 : AuxNs2909 (aux_sym_352 (E i) (E j)) := of_zmod_prime_lem_7 hE hij
  have h_step_18853 : AuxNs2909 aux_sym_5085 := (aux_lem_9246 hE fun α => α = i ∨ α = j).snd
  have hind : Indep (aux_sym_352 (E i) (E j)) aux_sym_5085 := by
    refine aux_lem_4968 hE (fun α => α = i ∨ α = j) (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [aux_sym_352, h i (Or.inl rfl), h j (Or.inr rfl)]
    · funext a
      exact h a.1 a.2
  have h_step_25814 : ∀ α : {α // P α}, AuxNs5949 n (b α.1) := fun α => hb α.1
  have hy₀ : AuxNs3846 y₀ ∧ aux_sym_34 aux_sym_5085 y₀ := ⟨(aux_lem_11819 S h_step_25814).aux_sym_3123 aux_sym_5085 h_step_18853, aux_lem_11205 S h_step_25814 h_step_18853⟩
  have h_step_38681 := (card_eq_zero_of_nnreal_lem (N := N) hW (hb i) (hb j) hint hk hd).1
  have hC := finset_card_le_of_nnreal_lem S (a := fun _ => b i) (c := fun _ => b j) hW (fun _ => hb i) (fun _ => hb j)
    (fun _ => hint) h_step_38681 hk h_step_2549 hind hy₀ aux_sym_6589 hF t hZ'
  have h_step_25907 : zmodNnrealFinsetDef_3 S n N (fun _ => b i) (fun _ => b j) y₀ (E i) (E j) =
      aux_sym_8794 N (auxDef_1360 (zmodNnrealDef_33 S n b E i j)) := by
    refine eq_of_zmod_prime_lem_22 N fun w hw => ?_
    induction w using OnePoint.rec with
    | infty => exact absurd hw h_step_45899
    | coe x => exact (zmod_of_nnreal_lem_5 S hb hij hE x).symm
  have h_step_9445 := le_of_finset_lem N (auxDef_1360 (zmodNnrealDef_33 S n b E i j)) aux_sym_6589 (t • aux_sym_9505 W (aux_sym_352 L Z')) r
  have hip : ∑ α ∈ A, aux_sym_127 p n (b α) ≤ aux_sym_6129 (aux_sym_9505 W (aux_sym_352 L Z')) y₀ := by
    have h_step_10613 : Loc (aux_sym_352 L Z') := Loc.aux_sym_352 hZ'.1 hZ'.2.1
    have h_step_13645 : AuxNs3134 (aux_sym_9505 W (aux_sym_352 L Z')) := (aux_sym_9660 h_step_10613).aux_lem_32935 h_step_10613
    have h_step_23314 : ∀ α, AuxNs2909 (E α) := fun α => ((aux_iff_lem_1763 (E := E)).1 hE).1 α
    set g : {α // P α} → ℝ := fun a => aux_sym_6129 (aux_sym_9505 W (aux_sym_352 L Z')) (zmodPrimeNnrealDef_6 S n (b a.1) fun ω => E a.1 ω) with hg
    have hg0 : ∀ a, 0 ≤ g a := fun a => by
      simp only [hg]
      rw [aux_sym_876]
      exact aux_lem_3482 S (hb a.1) (h_step_23314 a.1) h_step_13645
    have hgA : ∀ a : {α // P α}, a.1 ∈ A → g a = aux_sym_127 p n (b a.1) := by
      intro a ha
      obtain ⟨Δ, h_step_26764, h_step_8040, h1, h2⟩ := hA a.1 ha
      simp only [hg]
      rw [aux_eq_lem_12077 h1 h2]
      exact aux_eq_lem_3433 S (hb a.1) (h_step_23314 a.1) h_step_8040
    have hsub : ∑ α ∈ A, aux_sym_127 p n (b α) = ∑ a ∈ A.subtype P, g a := by
      rw [Finset.sum_congr rfl fun a ha => hgA a (Finset.mem_subtype.1 ha),
        Finset.sum_subtype_eq_sum_filter (fun α => aux_sym_127 p n (b α)),
        Finset.filter_true_of_mem fun α hα => ?_]
      rintro (h | h)
      · exact h_step_51209 (h ▸ hα)
      · exact h_step_7165 (h ▸ hα)
    rw [hsub]
    refine (Finset.sum_le_univ_sum_of_nonneg hg0).trans ?_
    exact sum_lem_175 _ Finset.univ _
  rw [h_step_25907] at hC
  have aux_sym_6142 : (0 : ℝ) ≤ N.card * t := by positivity
  have := mul_le_mul_of_nonneg_left hip aux_sym_6142
  linarith

end aux_sym_9833
