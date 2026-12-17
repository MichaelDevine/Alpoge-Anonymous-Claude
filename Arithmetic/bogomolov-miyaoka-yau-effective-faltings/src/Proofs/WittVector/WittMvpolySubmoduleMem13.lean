import Proofs.WittVector.WittMvpolySubmoduleEq26

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21.AuxNs1782
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem aeval_mem_lem_6 {ω : ι → ℝ} {c : ℝ} {F : MvPolynomial (Fin 2) (aux_sym_7932 p)} {δ : ℕ} (hF : F.IsHomogeneous δ)
    {x y : AuxNs1114 p 2 ι} (hx : x ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω c) (hy : y ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω c) :
    aeval ![x, y] F ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (δ * c) :=
  aux_le_lem_1667 ω c δ (aeval_mem_of_mvpoly_submodule_lem_3 hF hx hy)

theorem mvpoly_aeval_mem_lem_5 {σ : Type} {ω : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (x : σ → AuxNs1114 p 2 ι)
    (hx : ∀ i, x i ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω c) (F : MvPolynomial σ (aux_sym_7932 p)) :
    aeval x F ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (F.totalDegree * c) := by
  have h1 : (1 : AuxNs1114 p 2 ι) ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω 0 := by
    rw [aux_sym_6919]; intro a ha
    rw [← C_1, C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; simp [aux_sym_377]
  have aux_sym_8200 : ∀ (d : σ →₀ ℕ) (s : Finset σ), ∏ i ∈ s, x i ^ d i ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (∑ i ∈ s, (d i : ℝ) * c) := by
    classical
    intro d s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s aux_sym_10975 ih =>
      rw [Finset.prod_insert aux_sym_10975, Finset.sum_insert aux_sym_10975]
      exact aux_sym_3570 (aux_mem_lem_1507 (hx a) _) ih
  have hsum : aeval x F = ∑ d ∈ F.support, aeval x (monomial d (F.coeff d)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aux_lem_17059 ?_ (aux_sym_8200 d d.support))
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := le_totalDegree hd
  exact_mod_cast (show ∑ i ∈ d.support, d i ≤ F.totalDegree from this)

theorem mvpoly_mem_lem_36 (g : MvPolynomial ι ℤ) : aux_sym_9980 p 2 g ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 g.totalDegree := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := mvpoly_aeval_mem_lem_5 (p := p) (ω := 1) zero_le_one
    (fun l : ι => (aux_sym_3790 p (fun _ : ι => 2) (aux_sym_7932 p) l).coeff 0 ^ p ^ (2 - 1)) (fun l => by
      simp only [aux_sym_3790, WittVector.coeff_mk, Nat.ofNat_pos, dite_true, Nat.add_one_sub_one, pow_one]
      exact aux_mem_lem_1147 _ p (le_of_eq (by simp only [aux_sym_3308, Pi.one_apply, one_mul]; field_simp; ring)))
    (map (Int.castRingHom (aux_sym_7932 p)) g)
  refine aux_lem_17059 ?_ h
  rw [mul_one]
  exact_mod_cast Finset.sup_mono (support_map_subset _ _)

variable {r : ℕ} (f : aux_sym_371 r)

def aux_sym_270 (x : WittVector p (AuxNs1114 p 2 (AuxNs4792 r))) : Prop :=
  x.coeff 0 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (1 / p) ⊓ submoduleDef_45 p _ (aux_sym_7932 p) (fun l => (aux_sym_257 r l : ℝ)) (1 / p) ∧
    x.coeff 1 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 1 ⊓ submoduleDef_45 p _ (aux_sym_7932 p) (fun l => (aux_sym_257 r l : ℝ)) 1

theorem aux_lem_12292 (l : AuxNs4792 r) (hl : aux_sym_257 r l = 1) : aux_sym_270 (p := p) (symbol p 2 (X l)) := by
  have hX : ∀ {ω : AuxNs4792 r → ℝ} {γ : ℝ} (v : aux_sym_384 fun _ : AuxNs4792 r => 2), ω v.1.1 * aux_sym_3308 p v ≤ γ →
      (X v : AuxNs1114 p 2 (AuxNs4792 r)) ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω γ := fun v h => by
    simpa using aux_mem_lem_1147 (p := p) v 1 (by simpa using h)
  rw [aux_sym_270, mvpoly_coeff_eq_lem_54, mvpoly_coeff_eq_lem_13]
  refine ⟨⟨hX _ ?_, hX _ ?_⟩, ⟨hX _ ?_, hX _ ?_⟩⟩ <;> simp only [hl, Pi.one_apply, Nat.cast_one, one_mul] <;>
    first | exact le_of_eq (aux_lem_4912 _ rfl) | exact le_of_eq (aux_lem_20484 _ rfl)

theorem aux_lem_263 (hs : AuxNs4823) (hp : p ≠ 2) {x y : WittVector p (AuxNs1114 p 2 (AuxNs4792 r))} (hx : aux_sym_270 x)
    (hy : aux_sym_270 y) : aux_sym_270 (x + y) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : ∀ ω : AuxNs4792 r → ℝ, x.coeff 0 ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (1 / p) → y.coeff 0 ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (1 / p) →
      aeval ![x.coeff 0, y.coeff 0] (aux_decl_454 p) ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω 1 := fun ω h₁ h₂ => by
    have := aeval_mem_lem_6 (hs p hp).1 h₁ h₂
    rwa [mul_one_div_cancel hp0] at this
  refine ⟨?_, ?_⟩
  · rw [WittVector.add_coeff_zero]; exact add_mem hx.1 hy.1
  · rw [coeff_eq_of_witt_lem_5 hs hp]
    exact add_mem (add_mem hx.2 hy.2) ⟨hc _ hx.1.1 hy.1.1, hc _ hx.1.2 hy.1.2⟩

theorem of_mvpoly_lem_430 (hs : AuxNs4823) (hp : p ≠ 2) (g : MvPolynomial (AuxNs4792 r) ℤ)
    (hg : g = f.aux_decl_90 ∨ g = f.snd) : aux_sym_270 (symbol p 2 g) := by
  have ha := aux_lem_12292 (p := p) (Sum.inl 0 : AuxNs4792 r) rfl
  have hb := aux_lem_12292 (p := p) (Sum.inl 1 : AuxNs4792 r) rfl
  have hab : aux_sym_270 (p := p) (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (AuxNs4792 r) ℤ)) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (AuxNs4792 r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _]
    exact aux_lem_263 hs hp ha hb
  rcases hg with rfl | rfl
  · simp only [aux_sym_371.aux_decl_90]
    generalize f.aux_sym_288 = i
    fin_cases i
    · exact ha
    · exact hb
    · exact hab
  · simp only [aux_sym_371.snd]
    generalize f.aux_sym_288 = i
    fin_cases i
    · exact hb
    · exact ha
    · exact ha

theorem mem_of_mvpoly_lem_18 (hs : AuxNs4823) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (aux_sym_7932 p)} (hh : auxDef_9103 B A) :
    aux_sym_172 B A (symbol p 2 f.aux_decl_90) (symbol p 2 f.snd) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 3 := by
  obtain ⟨δ, hB, hA, -, h2⟩ := hh
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx := of_mvpoly_lem_430 f hs hp _ (Or.inl rfl)
  have hy := of_mvpoly_lem_430 f hs hp _ (Or.inr rfl)
  have hpp : (p : ℝ) * (1 / p) = 1 := by field_simp
  have hδ : (δ : ℝ) * (1 / p) ≤ 1 := by
    rw [mul_one_div, div_le_one hp0]; exact_mod_cast (by omega : δ ≤ p)
  have hW : aux_sym_7010 (symbol p 2 f.aux_decl_90) (symbol p 2 f.snd) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 2 :=
    sub_mem (aux_lem_17059 (by rw [hpp]; norm_num) (aux_sym_3570 (aux_mem_lem_1507 hx.1.1 p) hy.2.1))
      (aux_lem_17059 (by rw [hpp]; norm_num) (aux_sym_3570 (aux_mem_lem_1507 hy.1.1 p) hx.2.1))
  rw [aux_sym_172]
  refine add_mem (aux_lem_17059 ?_ (aux_sym_3570 (aeval_mem_lem_6 hB hx.1.1 hy.1.1) hW))
    (aux_lem_17059 ?_ (aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1507 hx.1.1 p) (aux_mem_lem_1507 hy.1.1 p)) (aeval_mem_lem_6 hA hx.1.1 hy.1.1)))
  · linarith
  · rw [hpp]; linarith

theorem mem_of_mvpoly_lem_42 (hs : AuxNs4823) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (aux_sym_7932 p)} (hh : auxDef_9103 B A) :
    aux_sym_9980 p 2 f.lead * aux_sym_172 B A (symbol p 2 f.aux_decl_90) (symbol p 2 f.snd) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (auxDef_11620 r) := by
  have hX : ∀ l : AuxNs4792 r, (X l : MvPolynomial (AuxNs4792 r) ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have hfst : f.aux_decl_90.totalDegree ≤ 1 := by
    simp only [aux_sym_371.aux_decl_90]; generalize f.aux_sym_288 = i
    fin_cases i
    · exact hX _
    · exact hX _
    · exact (totalDegree_add _ _).trans (max_le (hX _) (hX _))
  have hsnd : f.snd.totalDegree ≤ 1 := by
    simp only [aux_sym_371.snd]; generalize f.aux_sym_288 = i
    fin_cases i <;> exact hX _
  have hunit : f.aux_sym_303.totalDegree ≤ 1 := by
    simp only [aux_sym_371.aux_sym_303]; split_ifs
    · exact hX _
    · simp
  have htop : f.top.totalDegree ≤ 2 := by
    simp only [aux_sym_371.top]; split_ifs
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_
      · have := hX (Sum.inr (f, 3)); simp only [aux_sym_371.aux_sym_2394]; omega
      · have := hX (Sum.inr (f, 4)); simp only [aux_sym_371.aux_sym_2394]; omega
    · omega
  have hlead : f.lead.totalDegree ≤ 3 * f.e := by
    have h2 : (f.aux_sym_2394 2).totalDegree ≤ 1 := hX _
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)))
      (totalDegree_pow _ _)).trans ?_
    have := Nat.mul_le_mul_left 2 hunit
    have := Nat.mul_le_mul_left f.e h2
    have := Nat.mul_le_mul_left (f.e - 1) htop
    have : 1 ≤ f.e := by rcases f with x | x <;> simp [aux_sym_371.e]
    zify [this] at *
    nlinarith
  have he : f.e ≤ r ^ 2 + 1 := by
    rcases f with x | x
    · simp only [aux_sym_371.e, Sum.elim_inl]; have := x.2.2.1.isLt; omega
    · simp [aux_sym_371.e]
  have aux_sym_5024 : 3 * f.e + 3 ≤ auxDef_11620 r := by
    have h3 : 3 * (r ^ 2 + 1) + 3 ≤ 8 * (r + 1) ^ 3 := by
      ring_nf; nlinarith [Nat.zero_le (r ^ 3), Nat.zero_le r, Nat.zero_le (r ^ 2)]
    simp only [auxDef_11620]; omega
  refine aux_lem_17059 ?_ (aux_sym_3570 (mvpoly_mem_lem_36 f.lead) (mem_of_mvpoly_lem_18 f hs hp hh))
  have : (f.lead.totalDegree : ℝ) + 3 ≤ auxDef_11620 r := by exact_mod_cast (by omega : f.lead.totalDegree + 3 ≤ auxDef_11620 r)
  exact this

end aux_sym_5167.Flat.AuxNs21.AuxNs1782

namespace aux_sym_5167.Flat.AuxNs21

theorem aux_lem_18515 : AuxNs808 := by
  intro hs p _ r f 𝒲 o G B A hp he hh hg
  exact ⟨AuxNs1782.mem_of_mvpoly_lem_18 f hs hp hh, AuxNs1782.mem_of_mvpoly_lem_42 f hs hp hh,
    WittMvpolyNs6.mem_of_mvpoly_lem_101 f hs hp he hh hg⟩

end aux_sym_5167.Flat.AuxNs21
