import Proofs.Scheme.SchemeNumberFieldMvpoly3
import Proofs.Matrix.MatrixDetTrace59
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq15
import Proofs.NumberField.NumberFieldMatrixSubmodule12
import Proofs.NumberField.NumberFieldMatrixTraceExists
set_option autoImplicit false
noncomputable section
section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem aux_mem_lem_2177 (l : aux_sym_3875) {𝔲 : Sub r} {c : ℕ} (s : aux_sym_1601 (aux_decl_215 g 𝔲) c) : ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, auxDef_2505 A) → aux_sym_1601 𝔩 N → aux_sym_1601 (aux_decl_215 g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → ∀ A ∈ aux_decl_215 g 𝔲, aux_sym_345 γ.1 * A * aux_sym_345 γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.aux_sym_1008 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.fld_164 g r).1 ℚ).1 _).1 ((l.fld_164 g r).2.2.1 γ hγ).1
    have := (((l.fld_164 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [aux_sym_2941])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← aux_sym_2869, mul_inv_cancel, show aux_sym_345 (1 : aux_sym_5458 (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [aux_sym_6869]
  obtain ⟨γ₀, h0, hc⟩ := s
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have aux_sym_10648 := aux_le_lem_8661 l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (aux_decl_215 g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((aux_decl_215 g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (aux_sym_10648 hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (aux_sym_10648 hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : aux_decl_215 g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := aux_decl_215 g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end aux_sym_2832.aux_sym_7288
end
namespace AuxNs893.L
open Matrix Complex aux_sym_9078 aux_sym_2832 aux_sym_2832.aux_sym_6662
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht aux_sym_638 aux_sym_7939 AuxStruct196 auxDef_6 aux_sym_10014 aux_sym_7848 aux_sym_9930)
variable {g r : ℕ}

theorem prod_le_of_complex_sum_lem {κ : Type} [Fintype κ] [DecidableEq κ] {n N B q₀ e : ℕ} (aux_sym_9096 : ∀ (ι : Type) (A : ι → Fin n → ℤ) (b : ι → ℤ),
    (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) → (∃ x : Fin n → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : Fin n → ℤ),
      0 < q ∧ q ≤ B ∧ (∀ k, |z k| ≤ B) ∧ ∀ i, ∑ k, A i k * z k = q * b i) (aux_sym_10678 : 1 ≤ N) {a : Fin n → κ → ℕ}
    (ha : ∀ i k, a i k ≤ N) {u : κ → ℂ} {k : κ} (u0 : u k ≠ 0) {aux_sym_10320 : ℂ} (t0 : aux_sym_10320 ≠ 0) (q0 : 0 < q₀) {γ : κ → ℕ}
    (hγ : ∀ k', u k' = 0 → γ k' = 0) {j j' : Fin e → Fin n} (hj : ∀ k', u k' ≠ 1 →
      ∑ l, a (j l) k' = (if k' = k then q₀ else 0) + γ k' ∧ ∑ l, a (j' l) k' = γ k') :
    ∃ (q : ℕ) (z : Fin n → ℤ), 0 < q ∧ q ≤ B ∧ (∀ i, (z i).natAbs ≤ B) ∧
      u k ^ (q : ℤ) = ∏ i, ((∏ k', u k' ^ a i k') / aux_sym_10320) ^ z i := by
  classical
  have aux_sym_1323 : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have h_step_35620 : (1 : ℤ) ≤ N := by exact_mod_cast aux_sym_10678
  have ne : ∀ j : Fin e → Fin n, (∀ k', u k' = 0 → ∑ l, a (j l) k' = 0) → ∀ l, ∏ k', u k' ^ a (j l) k' ≠ 0 := fun j h l =>
    Finset.prod_ne_zero_iff.2 fun k' _ z => (pow_eq_zero_iff'.1 z).2
      (Finset.sum_eq_zero_iff.1 (h k' (pow_eq_zero_iff'.1 z).1) l (Finset.mem_univ l))
  have n1 := ne j fun k' z => by
    rw [(hj k' (z ▸ zero_ne_one)).1, hγ k' z, if_neg fun x : k' = k => u0 (x ▸ z)]
  have aux_sym_6544 := ne j' fun k' z => by rw [(hj k' (z ▸ zero_ne_one)).2, hγ k' z]
  have aux_sym_4293 : ∀ f : Fin n → ℝ, ∑ i, f i * ((∑ l, ((if j l = i then (1 : ℝ) else 0) - if j' l = i then 1 else 0)) / q₀) =
      (∑ l, f (j l) - ∑ l, f (j' l)) / q₀ := fun f => by
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_sub]
  obtain ⟨q, z, a1, a2, a3, aux_sym_6438⟩ := aux_sym_9096 (Fin n ⊕ Option κ)
    (Sum.elim (fun i i' => if i' = i ∧ ∏ k', u k' ^ a i k' = 0 then 1 else 0)
      fun o i => o.elim 1 fun k' => if u k' = 1 then 0 else a i k')
    (Sum.elim 0 fun o => o.elim 0 fun k' => if u k' ≠ 1 ∧ k' = k then 1 else 0) (by
      rintro (i | _ | k')
      · exact ⟨by simp, fun i' => by simp only [Sum.elim_inl]; split_ifs <;> simp [aux_sym_10678]⟩
      · exact ⟨by simp, fun i' => by simp [aux_sym_10678]⟩
      · exact ⟨by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [aux_sym_10678],
          fun i' => by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [ha]⟩) ⟨_, fun x => (aux_sym_4293 _).trans (by
      rcases x with i | _ | k'
      · have m1 : ∀ l, ¬ (j l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => n1 l (y.1 ▸ y.2)
        have aux_sym_1112 : ∀ l, ¬ (j' l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => aux_sym_6544 l (y.1 ▸ y.2)
        simp [m1, aux_sym_1112]
      · simp
      · by_cases y : u k' = 1
        · simp [y]
        · simp only [Sum.elim_inr, Option.elim, if_neg y, Int.cast_natCast, ← Nat.cast_sum, (hj k' y).1, (hj k' y).2]
          by_cases w : k' = k
          · simp [w, aux_sym_1323, w ▸ y]
          · simp [w])⟩
  clear aux_sym_9096 aux_sym_4293 ne n1 aux_sym_6544 hj hγ
  refine ⟨q, z, a1, a2, fun i => by have := abs_le.1 (a3 i); omega, ?_⟩
  have z0 : ∀ i, ∏ k', u k' ^ a i k' = 0 → z i = 0 := fun i y => by simpa [y] using aux_sym_6438 (.inl i)
  have aux_sym_7014 : ∑ i, z i = 0 := by simpa using aux_sym_6438 (.inr none)
  simp only [div_zpow, Finset.prod_div_distrib, sum_prod_eq_of_finset_lem_13 t0, aux_sym_7014, zpow_zero, div_one, ← Finset.prod_zpow, ← zpow_natCast,
    ← _root_.zpow_mul]
  rw [Finset.prod_comm, ← Finset.prod_ite_eq_of_mem' Finset.univ k (fun _ => u k ^ (q : ℤ)) (Finset.mem_univ k)]
  refine Finset.prod_congr rfl fun k' _ => ?_
  by_cases y : u k' = 1
  · split_ifs with w
    · rw [← w, y]; simp
    · simp [y]
  by_cases aux_sym_3129 : u k' = 0
  · rw [if_neg fun x : k' = k => u0 (x ▸ aux_sym_3129)]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rcases Nat.eq_zero_or_pos (a i k') with v | v
    · simp [v]
    · rw [z0 i (Finset.prod_eq_zero (Finset.mem_univ k') (by rw [aux_sym_3129, zero_pow v.ne'])), mul_zero, zpow_zero]
  have := aux_sym_6438 (.inr (some k'))
  simp only [Sum.elim_inr, Option.elim, ne_eq, y, if_false, not_false_eq_true, true_and] at this
  rw [sum_prod_eq_of_finset_lem_13 aux_sym_3129, this]
  split_ifs with w
  · rw [w, mul_one]
  · simp

theorem eq_zero_of_finset_lem_3 {M : ℕ} {𝔲 : aux_sym_2832.Sub r} {s : Finset (aux_sym_9930 r)} (hs : Function.Bijective fun (S : 𝔲) (m : s) => aux_sym_7848 S.1 m.1)
    (c : aux_sym_6554 r → aux_sym_6119 g M) (k : aux_sym_3063 g r M) : ∃ (q₀ : ℕ) (β β' : aux_sym_3063 g r M →₀ ℕ), 0 < q₀ ∧ sumDef_207 𝔲 β β' ∧ ∀ k', k' ≠ (none, c none) →
      (∀ m ∈ s, k' ≠ (some m, c (some m))) → β k' = (if k' = k then q₀ else 0) ∧ β' k' = 0 := by
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  obtain ⟨q, q0, n, hn⟩ := exists_of_matrix_lem_7 (of fun (m : s) (_ : Unit) => aux_sym_317 k.1 ⬝ᵥ (e m).1 *ᵥ aux_sym_317 k.1)
  have sp : ∀ m, ((n m ()).toNat : ℚ) = (-n m ()).toNat + q * (aux_sym_317 k.1 ⬝ᵥ (e m).1 *ᵥ aux_sym_317 k.1) := fun m => by
    have a : ((n m () : ℤ) : ℚ) = q * (aux_sym_317 k.1 ⬝ᵥ (e m).1 *ᵥ aux_sym_317 k.1) := congrFun (congrFun hn m) ()
    rw [← a]
    exact_mod_cast (by omega : ((n m ()).toNat : ℤ) = (-n m ()).toNat + n m ())
  refine ⟨q, .single k q + ∑ m : s, .single (some m.1, c (some m.1)) (-n m ()).toNat +
    .single (none, c none) (∑ m : s, (n m ()).toNat), ∑ m : s, .single (some m.1, c (some m.1)) (n m ()).toNat +
    .single (none, c none) (q + ∑ m : s, (-n m ()).toNat), q0, ⟨?_, fun S hS => ?_⟩, fun k' x y => ?_⟩
  · simp only [map_add, map_sum, Finsupp.degree_single]; ring
  · let φ : (aux_sym_3063 g r M →₀ ℕ) →+ ℚ := Finsupp.liftAddHom fun k =>
      (AddMonoidHom.mulRight (aux_sym_317 k.1 ⬝ᵥ S *ᵥ aux_sym_317 k.1)).comp (Nat.castAddMonoidHom ℚ)
    have p : ∀ k a, φ (.single k a) = a * (aux_sym_317 k.1 ⬝ᵥ S *ᵥ aux_sym_317 k.1) := fun k a => Finsupp.liftAddHom_apply_single ..
    have lin : ∀ v : Fin r → ℚ, v ⬝ᵥ (∑ m : s, aux_sym_7848 S m.1 • e m).1 *ᵥ v = ∑ m : s, aux_sym_7848 S m.1 * (v ⬝ᵥ (e m).1 *ᵥ v) :=
      fun v => by simp [sum_mulVec, dotProduct_sum, smul_mulVec]
    have aux_sym_2758 : (⟨S, hS⟩ : 𝔲) = ∑ m : s, aux_sym_7848 S m.1 • e m := hs.1 (funext fun m => ((lin _).trans
      ((Finset.sum_congr rfl fun a _ => congrArg (aux_sym_7848 S a.1 * ·) (congrFun (he a) m)).trans (by simp [Pi.single_apply]))).symm)
    rw [← aux_sym_2758] at lin
    change φ _ = φ _
    simp only [map_add, map_sum, p, sp, add_mul, Finset.sum_add_distrib, show (aux_sym_317 none : Fin r → ℚ) = 0 from rfl,
      zero_dotProduct, mul_zero, add_zero]
    rw [lin (aux_sym_317 k.1), add_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => (congrArg _ (mul_comm _ _)).trans (mul_assoc _ _ _).symm)
  · have y' : ∀ m : s, k' ≠ (some m.1, c (some m.1)) := fun m => y m.1 m.2
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_eq_of_ne x, Finsupp.single_eq_of_ne (y' _),
      Finset.sum_const_zero, add_zero, and_true]
    simp [Finsupp.single_apply, eq_comm]

theorem finrank_card_le_of_complex_lem (k : AuxStruct297) [FiniteDimensional ℚ k] {ι : Type} [Fintype ι] {x : ι → ℂ} {B : ℕ}
    (h : ∀ i, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ x i ^ (q : ℤ) ∈ k) : ∃ K : AuxStruct297, FiniteDimensional ℚ K ∧ k ≤ K ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * B ^ Fintype.card ι ∧ ∀ i, x i ∈ K := by
  classical
  choose q q0 aux_sym_9753 m using h
  choose S c aux_sym_6263 using fun i => aux_decl_388 (Int.natCast_ne_zero.2 (q0 i).ne') (x i ^ (q i : ℤ))
  obtain ⟨K, a, b, d, e⟩ := aux_decl_182 k ι x (Fintype.piFinset S) fun σ hσ =>
    Fintype.mem_piFinset.2 fun i => aux_sym_6263 i _ (by rw [← map_zpow₀, hσ _ (m i)])
  refine ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ ?_), e⟩
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => (c i).trans (aux_sym_9753 i)
theorem prod_of_complex_finset_lem (h0 : auxDef_6) (k : AuxStruct297) [NumberField k] {ι : Type} (s : Finset ι) {x : ι → ℂ} (h : ∀ i, x i ∈ k) :
    aux_decl_106 (∏ i ∈ s, x i) ≤ ∑ i ∈ s, aux_decl_106 (x i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (aux_eq_lem_15254 h0 k (one_mem k) 0).le
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (aux_lem_24192 h0 k (h a) (prod_mem fun i _ => h i)).trans (add_le_add_right ih _)

theorem aux_sym_6787 (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (X : aux_sym_2594.Ext) (h0 : auxDef_6) (aux_sym_7426 : auxDef_9242)
    (lc : ∀ g M, AuxNs34 7 g M → ∀ r R, aux_sym_9622 g r M R → ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, aux_sym_7939 M T k y →
      ∃ N : ℕ, aux_sym_1601 (aux_sym_10014 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ aux_sym_3620.E 40 R) : auxDef_7592 := by
  classical
  intro g M lv r 𝔲 D R ⟨aux_sym_8806, hn, hα, sp⟩
  have hM : M ≤ R := (aux_sym_3620.aux_le_lem_6896 95 M).trans aux_sym_8806.1
  have hR : aux_sym_3620.aux_sym_6058 R := le_trans (Nat.le_add_left _ g) ((aux_sym_3620.aux_le_lem_6896 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans aux_sym_8806.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans aux_sym_8806.2
  have aux_sym_6736 : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, aux_sym_4565⟩ := aux_sym_7288.aux_lem_5195 G l b
    (aux_sym_7426 g M ⟨lv.1, (Nat.factorial_dvd_factorial (aux_sym_3620.aux_le_lem_9176 (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, aux_sym_9096⟩ := aux_sym_6390.aux_lem_22248 (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R aux_sym_8806
  have h_step_33566 := le_refl R
  have aux_sym_2622 := le_refl (aux_sym_3620.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, aux_sym_2158⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (aux_sym_3063 g r M)) +
    Fintype.card (aux_sym_3063 g r M × aux_sym_3063 g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, aux_sym_10091, hc⟩ := ((((AuxNs6062.const C).mul AuxNs6062.aux_decl_6).pow (aux_sym_3620.E 40 R)).add (AuxNs6062.const R)).aux_sym_249 (c' := aux_sym_3620.E 45 R) (by
    rw [← aux_sym_2158, ← eB]; exact (aux_sym_3620.aux_sym_302 (k := 44) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))))
  have M0 := lv.1
  generalize aux_sym_3620.E 40 R = c₁ at lc hc
  generalize aux_sym_3620.E 45 R = c₂ at aux_sym_10091
  clear aux_sym_2622 be hR aux_sym_8806 lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, aux_sym_6157, ⟨s, cc, hs, x0, x1⟩, -⟩ := aux_sym_4565 p pm
  clear aux_sym_4565
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T aux_sym_6157.1)
  have t0 := (aux_sym_6339 y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : aux_sym_3063 g r M → ℂ, ∀ k, aux_sym_2832.co M T k = aux_sym_2832.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, aux_sym_2832.co M T k = aux_sym_2832.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have aux_sym_5344 : ∀ i, aux_sym_2832.aux_sym_176 D.α (aux_sym_2832.co M T) i = aux_sym_2832.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [aux_sym_2832.aux_sym_176, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, AuxNs462.θ, ← aux_sym_6662.eq_of_complex_lem_200 ((D.sep p pm T aux_sym_6157.1).2 ⟨1, one_mem _, T, aux_sym_6157, (aux_sym_2832.aux_sym_324 T).symm⟩), aux_sym_638, aux_sym_5344, aux_sym_5344,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ aux_decl_106 (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := aux_sym_6363 h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, aux_sym_3262, hβ⟩ := eq_zero_of_finset_lem_3 hs cc j
    obtain ⟨γ, f, aux_sym_6713, hf⟩ := D.gen T aux_sym_6157.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, aux_sym_3262⟩, ⟨aux_sym_3262.1.symm, fun S x => (aux_sym_3262.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, aux_sym_6438⟩ := prod_le_of_complex_sum_lem (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (aux_sym_9096 ι R A a x).2) aux_sym_6736
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (aux_sym_5344 i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => aux_sym_6713 k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at aux_sym_6438
    refine ⟨q, a1, a2, aux_sym_6438 ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [aux_sym_6438]
    refine (prod_of_complex_finset_lem h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [aux_eq_lem_15254 h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((aux_sym_10306 h0 y _).trans hh) (aux_le_lem_4734 h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, aux_sym_7216, aux_sym_2718⟩ := finrank_card_le_of_complex_lem k (x := fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (aux_sym_6091.aux_sym_5345.aux_eq_lem_1395 M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := aux_sym_1319 K
  have hU : ∀ j, aux_decl_106 (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (aux_lem_31490 h0 K (aux_sym_2718 (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (aux_sym_2718 (some _)) (zpow_mem (aux_sym_2718 (some _)) _)⟩)
    ⟨aux_sym_6157.1, aux_sym_2718 none, fun i => by rw [aux_sym_638, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, aux_sym_7288.aux_lem_28396 l D pm aux_sym_6157 (aux_sym_7288.aux_mem_lem_2177 l (aux_lem_27832 ((aux_lem_7208 X D.symm).2 R sp)) _ N
    (aux_sym_7288.aux_le_lem_5655 l aux_sym_7288.aux_lem_21913 aux_sym_6157.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (aux_sym_6339 _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) aux_sym_10091))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast aux_sym_7216.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (aux_sym_3063 g r M × aux_sym_3063 g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have aux_sym_6438 := Finset.sum_le_card_nsmul Finset.univ (fun i : aux_sym_3063 g r M × aux_sym_3063 g r M => aux_decl_106 (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (aux_lem_24192 h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (aux_sym_2718 (some _))
      (zpow_mem (aux_sym_2718 (some _)) _)).trans (by
      have := aux_eq_lem_15254 h0 K (x := u i.2) (aux_sym_2718 (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at aux_sym_6438
  rw [aux_sym_8026 h0]
  have aux_sym_6135 := aux_sym_6438.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 aux_sym_6135
  change _ + ∑ i : aux_sym_3063 g r M × aux_sym_3063 g r M, aux_decl_106 (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end AuxNs893.L
