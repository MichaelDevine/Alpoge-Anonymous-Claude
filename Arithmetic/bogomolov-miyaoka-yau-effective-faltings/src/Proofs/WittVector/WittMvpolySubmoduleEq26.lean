import Proofs.WittVector.WittMvpolySubmoduleLe12

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21.WittMvpolyNs6
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10058 AuxNs1782
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

variable {p : ℕ} [Fact p.Prime] {r : ℕ} (f : aux_sym_371 r) {𝒲 : Type} {o : 𝒲 → Fin 6 → ℝ} {G : 𝒲 → ℝ}

private theorem eq_of_mvpoly_lem_50 (x y : MvPolynomial (AuxNs4792 r) ℤ) : symbol p 2 (x * y) = symbol p 2 x * symbol p 2 y :=
  eval₂_mul _ _

private theorem eq_of_mvpoly_lem_129 (x : MvPolynomial (AuxNs4792 r) ℤ) (k : ℕ) : symbol p 2 (x ^ k) = symbol p 2 x ^ k :=
  eval₂_pow _ _

private theorem eq_of_mvpoly_lem_207 (x y : MvPolynomial (AuxNs4792 r) ℤ) : symbol p 2 (x - y) = symbol p 2 x - symbol p 2 y :=
  eval₂_sub _ _ _

private theorem coeff_mem_lem_49 : (symbol p 2 f.aux_decl_90).coeff 0 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (1 / p) ∧
    (symbol p 2 f.snd).coeff 0 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (1 / p) ∧ (symbol p 2 f.snd).coeff 1 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 1 := by
  have ha := coeff_mem_lem_33 (p := p) 1 (Sum.inl 0 : AuxNs4792 r)
  have hb := coeff_mem_lem_33 (p := p) 1 (Sum.inl 1 : AuxNs4792 r)
  have hab : (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (AuxNs4792 r) ℤ)).coeff 0 ∈
      submoduleDef_45 p _ (aux_sym_7932 p) 1 (1 / p) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (AuxNs4792 r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _, WittVector.add_coeff_zero]
    exact add_mem ha.1 hb.1
  unfold aux_sym_371.aux_decl_90 aux_sym_371.snd
  generalize f.aux_sym_288 = i
  fin_cases i
  exacts [⟨ha.1, hb⟩, ⟨hb.1, ha⟩, ⟨hab, ha⟩]

private theorem aux_sym_9480 : f.e * f.aux_sym_257 2 = f.k * f.aux_sym_257 0 + f.e * f.aux_sym_257 1 ∧ f.aux_sym_257 3 = 7 ∧ f.aux_sym_257 4 = 7 ∧
    f.e ≠ 0 ∧ f.k + 3 * f.e + 3 ≤ auxDef_11620 r := by
  have h : auxDef_11620 r = 8 * r ^ 3 + 24 * r ^ 2 + 24 * r + 8 := by unfold auxDef_11620; ring
  rcases f with x | j
  · have h₁ := x.2.2.1.2
    have h₂ := x.2.2.2.2
    refine ⟨?_, rfl, rfl, Nat.succ_ne_zero _, ?_⟩
    · show aux_sym_371.e (.inl x) * (21 * aux_sym_371.k (.inl x) + 20) =
        aux_sym_371.k (.inl x) * (7 * aux_sym_371.e (.inl x)) + aux_sym_371.e (.inl x) * (14 * aux_sym_371.k (.inl x) + 20)
      ring
    · show (x.2.2.2 : ℕ) + 3 * ((x.2.2.1 : ℕ) + 1) + 3 ≤ _
      omega
  · refine ⟨?_, rfl, rfl, one_ne_zero, ?_⟩
    · show 1 * (r + 2) = r * 1 + 1 * 2
      ring
    · show r + 3 * 1 + 3 ≤ _
      omega

private theorem aux_lem_24969 (hs : AuxNs4823) (hp : p ≠ 2) (hg : ∀ v, f.AuxStruct289 (o v) (G v)) :
    ∃ (u : ℕ) (Z : AuxNs1114 p 2 (AuxNs4792 r)), f.auxDef_5871 2 = u + 1 ∧
      f.auxDef_488 = 2 * u + f.e * f.aux_sym_257 2 + (f.e - 1) * (u + 1) ∧
      ((symbol p 2 f.aux_sym_303).coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 u fun _ => 0) ∧
      (symbol p 2 f.aux_sym_303).coeff 0 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (1 / p) ∧ (symbol p 2 f.aux_sym_303).coeff 1 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 1 ∧
      Z ∈ submoduleCoeffISupDef p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 4 (2 * u + 2) G ∧
      ((symbol p 2 f.aux_sym_303).coeff 0 ^ p) ^ 2 * aux_sym_7010 (symbol p 2 f.aux_decl_90) (symbol p 2 f.snd) =
        aux_sym_7010 (symbol p 2 f.top) (symbol p 2 f.aux_sym_303 * symbol p 2 f.snd) + Z := by
  cases hf : f.shift
  · have hu : symbol p 2 f.aux_sym_303 = 1 := by
      rw [aux_sym_371.aux_sym_303, hf, if_neg Bool.false_ne_true]
      exact eval₂_one _ _
    refine ⟨0, 0, by simp [aux_sym_371.auxDef_5871, hf], by simp [aux_sym_371.auxDef_488, aux_sym_371.auxDef_5871, hf], ?_, ?_, ?_,
      zero_mem _, ?_⟩ <;> rw [hu]
    · rw [WittVector.one_coeff_zero]
      exact aux_lem_21687 (aux_mem_lem_518 le_rfl (aux_mem_lem_1404 _) (aux_mem_lem_1404 _)) (by positivity) (by simp) (by simp)
    · rw [WittVector.one_coeff_zero]
      exact aux_lem_17059 (by positivity) (aux_mem_lem_1404 _)
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
      exact zero_mem _
    · rw [WittVector.one_coeff_zero, aux_sym_371.top, hf, if_neg Bool.false_ne_true, one_pow, one_pow, one_mul, one_mul,
        add_zero]
  · obtain ⟨-, w₃, w₄, -⟩ := aux_sym_9480 f
    have hu : f.aux_sym_303 = f.aux_sym_2394 3 := by rw [aux_sym_371.aux_sym_303, hf, if_pos rfl]
    have ht : f.top = f.aux_sym_2394 3 * f.aux_decl_90 - f.aux_sym_2394 4 * f.snd := by rw [aux_sym_371.top, hf, if_pos rfl]
    have hε := aux_mem_lem_2114 (p := p) (w := aux_sym_257 r) (g := f.aux_sym_198) (m := f.auxDef_5871) (o := o) (.inr (f, 3))
    have hA := aux_mem_lem_2114 (p := p) (w := aux_sym_257 r) (g := f.aux_sym_198) (m := f.auxDef_5871) (o := o) (.inr (f, 4))
    have hd := coeff_mem_lem_33 (p := p) 1 (.inr (f, 3) : AuxNs4792 r)
    rw [show aux_sym_257 r (.inr (f, 3)) = 7 from w₃] at hε
    rw [show aux_sym_257 r (.inr (f, 4)) = 7 from w₄] at hA
    have hl : (symbol p 2 f.aux_decl_90).coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 (1 : ℕ) fun v => o v 1 :=
      aux_mem_lem_2421 (aux_mem_lem_39 (g := f.aux_sym_198) 0) le_rfl le_rfl fun v => (hg v).least.1
    have hl' : (symbol p 2 f.snd).coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 (1 : ℕ) fun v => o v 1 :=
      aux_mem_lem_39 (g := f.aux_sym_198) 1
    have z₁ := aux_mem_lem_2682 (aux_mem_lem_2051 (aux_sym_5596 hl') 2) (sub_mem (aux_mem_lem_2682 (aux_sym_5596 hA.1) hε.2) (aux_mem_lem_2682 (aux_sym_5596 hε.1) hA.2))
    have z₂ := aux_mem_lem_2682 (aux_sym_5596 (aux_lem_195 hε.1 hl'))
      (aux_le_lem_7670 (aeval_mem_of_mvpoly_submodule_lem_3 (hs p hp).1 (aux_lem_195 hε.1 hl) (neg_mem (aux_lem_195 hA.1 hl'))))
    rw [hu, ht]
    refine ⟨7, _, by simp [aux_sym_371.auxDef_5871, hf], by simp [aux_sym_371.auxDef_488, aux_sym_371.auxDef_5871, hf], hε.1, hd.1, hd.2,
      add_mem (aux_lem_21687 z₁ (by norm_num) (by norm_num) fun v => ?_) (aux_lem_21687 z₂ (by norm_num) (by norm_num) fun v => ?_),
      ?_⟩
    · have := (hg v).aux_sym_5421.2.2.2 hf
      push_cast
      linarith
    · linarith [(hg v).aux_sym_5421.2.2.2 hf]
    · simp only [aux_sym_371.aux_sym_2394, eq_of_mvpoly_lem_207, eq_of_mvpoly_lem_50, aux_sym_7010, coeff_aeval_eq_of_witt_lem hs hp, coeff_lem_2 hs hp, coeff_eq_lem_89,
        coeff_eq_of_witt_lem_21, sub_pow_char, mul_pow]
      ring

private theorem coeff_aeval_mem_of_witt_lem (hs : AuxNs4823) (hp : p ≠ 2) {n L Y E M : WittVector p (AuxNs1114 p 2 (AuxNs4792 r))} (e k : ℕ)
    {a b c d : ℝ} (hn : n.coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 a fun v => o v 5)
    (hn₁ : n.coeff 1 ∈ submoduleCoeffISupDef p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 a fun _ => 0)
    (hY : Y.coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 b fun v => o v 3)
    (h_step_1081 : Y.coeff 1 ∈ submoduleCoeffISupDef p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 b fun _ => 0)
    (hE : E.coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 c fun v => o v 4)
    (h_step_20940 : E.coeff 1 ∈ submoduleCoeffISupDef p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 c fun _ => 0)
    (hL : L.coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 d fun v => o v 2)
    (hM : M.coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 2 d fun v => o v 1)
    (hom : ((e : ℝ) + 1) * a = k * b + (e + 1) * c)
    (rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = k * o v 3 + (e + 1) * (o v 4 + o v 1)) (hg : ∀ v, f.AuxStruct289 (o v) (G v)) :
    M.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * (n ^ (e + 1)).coeff 1 -
        (M.coeff 0 ^ p) ^ (e + 2) * (Y ^ k * E ^ (e + 1)).coeff 1 +
        M.coeff 0 ^ p * aeval ![(n ^ (e + 1)).coeff 0 * L.coeff 0 ^ (e + 1),
          -((Y ^ k * E ^ (e + 1)).coeff 0 * M.coeff 0 ^ (e + 1))] (aux_decl_454 p) ∈
      submoduleCoeffISupDef p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o (k + 3 * (e + 1) + 2) ((e + 1) * a + (e + 2) * d)
        fun v => (e + 1) * o v 5 + e * o v 2 + G v := by
  have e₀ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [coeff_lem_2 hs hp, mul_add ((M.coeff 0 ^ p) ^ (e + 2)), coeff_eq_lem_89, coeff_of_witt_lem_6, coeff_of_witt_lem_6,
    coeff_of_witt_lem_6]
  refine add_mem (sub_mem ?_ (add_mem ?_ ?_)) ?_
  · refine aux_lem_21687 (aux_mem_lem_2682 (aux_mem_lem_2682 (aux_sym_5596 hM) (aux_mem_lem_2051 (aux_sym_5596 hL) (e + 1)))
      (coeff_mem_of_witt_lem_9 hs hp hn hn₁ (e + 1))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).aux_sym_5421.2.2.1]]
  · refine aux_lem_21687 (aux_mem_lem_2682 (aux_mem_lem_2051 (aux_sym_5596 hM) (e + 2)) (aux_mem_lem_2682 (aux_sym_5596 (aux_lem_3189 hY k))
      (coeff_mem_of_witt_lem_9 hs hp hE h_step_20940 (e + 1)))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).aux_sym_5421.2.1, rel v]]
  · refine aux_lem_21687 (aux_mem_lem_2682 (aux_mem_lem_2051 (aux_sym_5596 hM) (e + 2)) (aux_mem_lem_2682 (aux_sym_5596 (aux_lem_3189 hE (e + 1)))
      (coeff_mem_of_witt_lem_9 hs hp hY h_step_1081 k))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).aux_sym_5421.1, rel v]]
  · refine aux_lem_21687 (aux_mem_lem_2682 (aux_sym_5596 hM) (aux_le_lem_7670 (aeval_mem_of_mvpoly_submodule_lem_3 (hs p hp).1
      (aux_mem_lem_2421 (aux_lem_195 (aux_lem_3189 hn (e + 1)) (aux_lem_3189 hL (e + 1))) ?_ ?_ fun v => ?_)
      (neg_mem (aux_lem_195 (aux_lem_195 (aux_lem_3189 hY k) (aux_lem_3189 hE (e + 1))) (aux_lem_3189 hM (e + 1))))))) ?_ ?_ fun v => ?_ <;>
      push_cast
    exacts [by linarith, by linarith, by linarith [rel v], by linarith, by linarith,
      by linarith [(hg v).aux_sym_5421.1, (hg v).nonneg 3, rel v]]

private theorem coeff_aeval_mem_of_mvpoly_lem_3 (hg : ∀ v, f.AuxStruct289 (o v) (G v)) {B : MvPolynomial (Fin 2) (aux_sym_7932 p)} {δ : ℕ}
    (hB : B.IsHomogeneous δ) (δ₁ : p ≤ 2 * δ + 1) (δ₂ : 2 * δ ≤ p + 1) :
    aeval ![(symbol p 2 f.aux_decl_90).coeff 0, (symbol p 2 f.snd).coeff 0] B ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 1 ∧
    ∀ x ∈ submoduleCoeffISupDef p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o (auxDef_11620 r - 1) (f.auxDef_488 + 2)
      fun v => f.auxDef_10798 (o v) + G v, aeval ![(symbol p 2 f.aux_decl_90).coeff 0, (symbol p 2 f.snd).coeff 0] B * x ∈
        mvpolySubmoduleCoeffDef p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o (auxDef_11620 r) (f.auxDef_488 + 5 / 2 + 1 / (2 * p))
          fun v => f.auxDef_10798 (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1 := by
  have p₂ := (Fact.out : p.Prime).two_le
  have p₀ : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel p₀.ne'
  have a₀ : (0 : ℝ) ≤ 1 / p := by positivity
  have a₁ := mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ 2 * δ + 1 by exact_mod_cast δ₁) a₀
  have a₂ := mul_le_mul_of_nonneg_right (show 2 * (δ : ℝ) ≤ p + 1 by exact_mod_cast δ₂) a₀
  have a₃ := mul_le_mul_of_nonneg_right (show (δ : ℝ) ≤ p by exact_mod_cast (by omega : δ ≤ p)) a₀
  obtain ⟨dl, h_step_29627, -⟩ := coeff_mem_lem_49 (p := p) f
  have hl : (symbol p 2 f.aux_decl_90).coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 (1 : ℕ) fun v => o v 1 :=
    aux_mem_lem_2421 (aux_mem_lem_39 (g := f.aux_sym_198) 0) le_rfl le_rfl fun v => (hg v).least.1
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 (1 : ℕ) fun v => o v 1 :=
    aux_mem_lem_39 (g := f.aux_sym_198) 1
  rw [show 1 / (2 * (p : ℝ)) = 1 / p / 2 by field_simp]
  refine ⟨aux_lem_17059 (by linarith) (aux_le_lem_1667 _ _ δ (aeval_mem_of_mvpoly_submodule_lem_3 hB dl h_step_29627)), fun x hx => aux_le_lem_4026 _
    (aux_lem_21687 (aux_mem_lem_2682 (aux_le_lem_10042 δ (aeval_mem_of_mvpoly_submodule_lem_3 hB hl hl')) hx) (by linarith) ?_ fun v => ?_)⟩
  · rw [Nat.cast_one]
    linarith
  · rw [div_eq_mul_one_div (o v 1)]
    linarith [mul_le_mul_of_nonneg_right (show 1 / 2 - 1 / (p : ℝ) / 2 ≤ δ * (1 / p) by linarith) ((hg v).nonneg 1)]

private theorem coeff_eq_lem_88 {e : ℕ} (he : f.e = e + 1) :
    symbol p 2 f.aux_sym_282 = symbol p 2 (f.aux_sym_2394 2) ^ (e + 1) * symbol p 2 f.top ^ (e + 1) -
      symbol p 2 (f.aux_sym_2394 0) ^ f.k * symbol p 2 (f.aux_sym_2394 1) ^ (e + 1) * (symbol p 2 f.aux_sym_303 * symbol p 2 f.snd) ^ (e + 1) ∧
    aux_sym_9980 p 2 f.lead = ((symbol p 2 f.aux_sym_303).coeff 0 ^ p) ^ 2 *
      ((symbol p 2 (f.aux_sym_2394 2) ^ (e + 1)).coeff 0 ^ p * ((symbol p 2 f.top).coeff 0 ^ p) ^ e) := by
  constructor
  · rw [aux_sym_371.aux_sym_282, he]
    simp only [eq_of_mvpoly_lem_207, eq_of_mvpoly_lem_50, eq_of_mvpoly_lem_129]
    ring
  · rw [of_mvpoly_lem_132, aux_sym_371.lead, he, Nat.add_sub_cancel]
    simp only [eq_of_mvpoly_lem_50, eq_of_mvpoly_lem_129, coeff_eq_lem_89, coeff_of_witt_lem_6]
    ring

private theorem aux_decl_119 {S : Type} [CommRing S] {c U n L W W' Z ρ₀ ρ₁ m₀ m₁ t₁ t₂ t₃ : S} (B A l l' : S)
    (key : c * n * L * W' = c * ρ₀ * m₁ - m₀ * ρ₁ + t₁ - t₂ + t₃) (shift : U ^ 2 * W = W' + Z) :
    c * (U ^ 2 * (n * L) * (B * W + l * l' * A)) = c * (B * (n * L * Z) + A * (U ^ 2 * (n * L) * (l * l'))) +
      B * (t₁ - t₂ + t₃) + (c * (ρ₀ * (B * m₁)) - ρ₁ * (B * m₀)) := by
  linear_combination B * key + c * B * n * L * shift

theorem mem_of_mvpoly_lem_101 (hs : AuxNs4823) (hp : p ≠ 2) (he : f.e < p) {B A : MvPolynomial (Fin 2) (aux_sym_7932 p)}
    (hh : auxDef_9103 B A) (hg : ∀ v, f.AuxStruct289 (o v) (G v)) :
    aux_sym_9980 p 2 f.lead * aux_sym_172 B A (symbol p 2 f.aux_decl_90) (symbol p 2 f.snd) ∈
    mvpolySubmoduleCoeffDef p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o (auxDef_11620 r) (f.auxDef_488 + 5 / 2 + 1 / (2 * p))
      (fun v => f.auxDef_10798 (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔
      submoduleDef_112 p 2 (auxDef_11620 r) aux_sym_371.aux_sym_282 := by
  obtain ⟨δ, hB, hA, δ₁, δ₂⟩ := hh
  obtain ⟨h_step_10505, aux_sym_9826⟩ := coeff_aeval_mem_of_mvpoly_lem_3 f hg hB δ₁ δ₂
  obtain ⟨-, h_step_41294⟩ := coeff_aeval_mem_of_mvpoly_lem_3 f hg hA δ₁ δ₂
  obtain ⟨u, Z, h_step_17928, h_step_50079, hU, h_step_35713, h_step_13188, aux_sym_5944, hW⟩ := aux_lem_24969 f hs hp hg
  obtain ⟨hom, -, -, e₀, step⟩ := aux_sym_9480 f
  obtain ⟨-, h_step_36688, dl₁⟩ := coeff_mem_lem_49 (p := p) f
  obtain ⟨e, hfe⟩ := Nat.exists_eq_add_one_of_ne_zero e₀
  obtain ⟨hρ, hlead⟩ := coeff_eq_lem_88 (p := p) f hfe
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hl : (symbol p 2 f.aux_decl_90).coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 (1 : ℕ) fun v => o v 0 :=
    aux_mem_lem_39 (g := f.aux_sym_198) 0
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 (1 : ℕ) fun v => o v 1 :=
    aux_mem_lem_39 (g := f.aux_sym_198) 1
  have hL : (symbol p 2 f.top).coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 (u + 1) fun v => o v 2 :=
    aux_mem_lem_2421 (aux_mem_lem_39 (g := f.aux_sym_198) 2) le_rfl (by rw [h_step_17928, Nat.cast_succ]) fun _ => le_rfl
  have hn : (symbol p 2 (f.aux_sym_2394 2)).coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 (f.aux_sym_257 2) fun v => o v 5 :=
    aux_mem_lem_39 (g := f.aux_sym_198) 5
  have hM : (symbol p 2 f.aux_sym_303 * symbol p 2 f.snd).coeff 0 ∈
      submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 2 (u + 1) fun v => o v 1 := by
    rw [coeff_eq_lem_89]
    exact aux_mem_lem_2421 (aux_lem_195 hU hl') (by norm_num) (by norm_num) fun _ => (zero_add _).ge
  have hN := aux_mem_lem_2682 (aux_sym_5596 (aux_lem_3189 hn (e + 1))) (aux_mem_lem_2051 (aux_sym_5596 hL) e)
  rw [← coeff_of_witt_lem_6 (symbol p 2 (f.aux_sym_2394 2))] at hN
  have e₁ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₁ : (0 : ℝ) ≤ f.k := Nat.cast_nonneg _
  rw [hfe] at hom step h_step_50079 he
  have aux_sym_10834 : (f.k : ℝ) + 3 * (e + 1) + 3 ≤ auxDef_11620 r := by exact_mod_cast step
  have h_step_43332 : (f.auxDef_488 : ℝ) = 2 * u + (e + 1) * f.aux_sym_257 2 + e * (u + 1) := by exact_mod_cast h_step_50079
  have order : ∀ v, f.auxDef_10798 (o v) = (e + 1) * o v 5 + e * o v 2 := fun v => by
    rw [aux_sym_371.auxDef_10798, hfe, Nat.cast_succ, add_sub_cancel_right]
  have aux_sym_8827 : ∀ v, G v ≤ o v 0 + o v 1 := fun v => by
    cases hf : f.shift
    · linarith only [(hg v).least.2.2 hf, (hg v).aux_sym_5421.1, (hg v).nonneg 3]
    · linarith only [(hg v).least.1, (hg v).aux_sym_5421.2.2.2 hf]
  have t₀ := aux_sym_9826 _ (aux_lem_21687 (aux_mem_lem_2682 hN aux_sym_5944) (by push_cast; linarith only [aux_sym_10834, e₁, k₁])
    (by push_cast; linarith only [h_step_43332]) fun v => by push_cast; linarith only [order v])
  have hY : (symbol p 2 (f.aux_sym_2394 0)).coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 (f.aux_sym_257 0) fun v => o v 3 :=
    aux_mem_lem_39 (g := f.aux_sym_198) 3
  have hE : (symbol p 2 (f.aux_sym_2394 1)).coeff 0 ∈ submoduleDef_104 p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 (f.aux_sym_257 1) fun v => o v 4 :=
    aux_mem_lem_39 (g := f.aux_sym_198) 4
  have second : ∀ i, (symbol p 2 (f.aux_sym_2394 i)).coeff 1 ∈
      submoduleCoeffISupDef p (aux_sym_257 r) f.aux_sym_198 f.auxDef_5871 o 1 (f.aux_sym_257 i) fun _ => 0 := fun i =>
    (aux_mem_lem_2114 (p := p) (w := aux_sym_257 r) (g := f.aux_sym_198) (m := f.auxDef_5871) (o := o) (.inr (f, i))).2
  have hom' : ((e : ℝ) + 1) * f.aux_sym_257 2 = f.k * f.aux_sym_257 0 + (e + 1) * f.aux_sym_257 1 := by exact_mod_cast hom
  have rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = f.k * o v 3 + (e + 1) * (o v 4 + o v 1) := fun v => by
    have := (hg v).rel
    rwa [hfe, Nat.cast_succ] at this
  have t₁ := aux_sym_9826 _ (aux_lem_21687 (coeff_aeval_mem_of_witt_lem f hs hp e f.k hn (second 2) hY (second 0) hE (second 1) hL hM hom' rel hg)
    (by linarith only [aux_sym_10834]) (by linarith only [h_step_43332]) fun v => by linarith only [order v])
  have t₂ := h_step_41294 _ (aux_lem_21687 (aux_mem_lem_2682 (aux_mem_lem_2682 (aux_mem_lem_2051 (aux_sym_5596 hU) 2) hN) (aux_mem_lem_2682 (aux_sym_5596 hl) (aux_sym_5596 hl')))
    (by push_cast; linarith only [aux_sym_10834, e₁, k₁]) (by push_cast; linarith only [h_step_43332])
    fun v => by push_cast; linarith only [order v, aux_sym_8827 v])
  have s₀ := coeff_mem_of_mvpoly_lem_10 (p := p) (k := auxDef_11620 r) (by omega) aux_sym_371.aux_sym_282 f
    (aux_lem_17059 (by rw [pp]; linarith only [aux_sym_10834, e₁, k₁]) (aux_sym_3570 h_step_10505
      (add_mem (aux_sym_3570 (aux_mem_lem_1507 h_step_35713 p) dl₁) (aux_sym_3570 (aux_mem_lem_1507 h_step_36688 p) h_step_13188))))
  have s₁ := coeff_mem_of_mvpoly_lem_2 (p := p) (k := auxDef_11620 r) (by omega) aux_sym_371.aux_sym_282 f
    (aux_lem_17059 (by rw [mul_add, pp]; linarith only [aux_sym_10834, e₁, k₁]) (aux_sym_3570 h_step_10505 (aux_mem_lem_1507 (aux_sym_3570 h_step_35713 h_step_36688) p)))
  rw [← coeff_lem_2 hs hp] at s₀
  rw [← coeff_eq_lem_89] at s₁
  have key := aux_sym_7139 hs hp (symbol p 2 (f.aux_sym_2394 2) ^ (e + 1))
    (symbol p 2 (f.aux_sym_2394 0) ^ f.k * symbol p 2 (f.aux_sym_2394 1) ^ (e + 1)) (symbol p 2 f.top)
    (symbol p 2 f.aux_sym_303 * symbol p 2 f.snd) e
  have unit : ((e + 1 : ℕ) : aux_sym_7932 p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd e.succ_pos ((CharP.cast_eq_zero_iff (aux_sym_7932 p) p _).1 h)) he.not_ge
  have sum := Submodule.add_mem_sup (add_mem (nsmul_mem (add_mem t₀ t₂) (e + 1)) t₁) (sub_mem (nsmul_mem s₀ (e + 1)) s₁)
  rw [nsmul_eq_mul, nsmul_eq_mul] at sum
  rw [← hρ] at key
  rw [← Submodule.smul_mem_iff _ unit, Algebra.smul_def, map_natCast, hlead, aux_sym_172, aux_decl_119 _ _ _ _ key hW]
  exact sum

end aux_sym_5167.Flat.AuxNs21.WittMvpolyNs6
