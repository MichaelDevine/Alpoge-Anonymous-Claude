module
public import Proofs.Derivation.DerivationMatrixDet10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix aux_sym_5167.V.aux_sym_6479
open Fintype (card)

section AuxNs3499
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

private theorem aux_sym_12 (y : z.A) : z.val y = z.φ y := by simp [AuxStruct13.val, y.2]

private theorem aux_lem_530 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  have h := aux_sym_12 z (⟨a, ha⟩ + ⟨b, hb⟩)
  rw [map_add] at h
  exact h.trans (congrArg₂ _ (aux_sym_12 z ⟨a, ha⟩).symm (aux_sym_12 z ⟨b, hb⟩).symm)

private theorem aux_lem_585 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  have h := aux_sym_12 z (⟨a, ha⟩ * ⟨b, hb⟩)
  rw [map_mul] at h
  exact h.trans (congrArg₂ _ (aux_sym_12 z ⟨a, ha⟩).symm (aux_sym_12 z ⟨b, hb⟩).symm)

private theorem aux_eq_lem_60 (n : ℤ) : z.val (n : K) = n := by
  have h := aux_sym_12 z (n : z.A)
  rw [map_intCast] at h
  simpa using h

private theorem aux_sym_290 : z.val (0 : K) = 0 := by
  simpa using aux_eq_lem_60 z 0

private theorem sum_lem_4 {α : Type} (s : Finset α) (a : α → K) (h : ∀ x, a x ∈ z.A) :
    z.val (∑ x ∈ s, a x) = ∑ x ∈ s, z.val (a x) := by
  classical
  refine Finset.induction_on s (by simpa using aux_sym_290 z) ?_
  intro x s hx ih
  rw [Finset.sum_insert hx, Finset.sum_insert hx, aux_lem_530 z (h x) (sum_mem fun y _ => h y), ih]

end AuxNs3499

private theorem aux_lem_304 (𝒢 : Germ ℚ) (r : ℚ) : (r : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (r : 𝒢.K) = r := by
  have hden : ((r.den : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
  have h_step_35170 : 𝒢.z.val ((r.den : ℤ) : 𝒢.K) = r.den := by simpa using aux_eq_lem_60 𝒢.z r.den
  have aux_sym_6653 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hinv := 𝒢.isLocal _ hden (by rw [h_step_35170]; exact aux_sym_6653)
  have hnum : ((r.num : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
  have hr : (r : 𝒢.K) = (r.num : 𝒢.K) * ((r.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  have hv1 : 𝒢.z.val ((r.den : ℤ) : 𝒢.K) * 𝒢.z.val (((r.den : ℤ) : 𝒢.K)⁻¹) = 1 := by
    rw [← aux_lem_585 𝒢.z hden hinv, mul_inv_cancel₀ (by exact_mod_cast r.den_nz)]
    simpa using aux_eq_lem_60 𝒢.z (K := 𝒢.K) 1
  rw [h_step_35170] at hv1
  refine ⟨hr ▸ mul_mem hnum hinv, ?_⟩
  rw [hr, aux_lem_585 𝒢.z hnum hinv, aux_eq_lem_60, eq_inv_of_mul_eq_one_right hv1]
  rw [← div_eq_mul_inv]
  exact Rat.num_div_den r

section AuxNs4866
variable {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K)

private def submoduleListDef (n : ℕ) : Submodule ℚ (ν → K) :=
  Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length ≤ n ∧ x = derivationListDef_3 v ℓ ∘ Ψ}

private theorem eq_of_list_lem_38 (i : κ) (ℓ : List κ) (g : K) :
    derivationListDef_3 v (i :: ℓ) g = v i (derivationListDef_3 v ℓ g) := rfl

private theorem sum_eq_lem_245 [Fintype κ] (c : κ → ℚ) (y : K) :
    (∑ a, (c a : K) • v a) y = ∑ a, (c a : K) * v a y := by
  simp [Derivation.smul_apply]

private theorem mem_of_derivation_sum_lem_2 [Fintype κ] {n : ℕ} (d : Derivation ℚ K K) (c : κ → ℚ)
    (hd : ∀ y, d y = ∑ a, (c a : K) * v a y) {g : ν → K} (hg : g ∈ submoduleListDef v Ψ n) :
    ⇑d ∘ g ∈ submoduleListDef v Ψ (n + 1) := by
  have key : submoduleListDef v Ψ n ≤ (submoduleListDef v Ψ (n + 1)).comap (d.toLinearMap.compLeft ν) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ℓ, hℓ, rfl⟩
    have h : d.toLinearMap.compLeft ν (derivationListDef_3 v ℓ ∘ Ψ) =
        ∑ a, c a • (derivationListDef_3 v (a :: ℓ) ∘ Ψ) := by
      funext l
      change d (derivationListDef_3 v ℓ (Ψ l)) = _
      rw [hd]
      simp [Finset.sum_apply, Rat.smul_def, eq_of_list_lem_38]
    simp only [SetLike.mem_coe, Submodule.mem_comap, h]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a :: ℓ, by simp; omega, rfl⟩)
  exact key hg

private theorem aux_mem_lem_2662 {n N : ℕ} (h : n < N) {g : ν → K} (hg : g ∈ submoduleListDef v Ψ n) :
    g ∈ aux_decl_581 v Ψ N := by
  have key : submoduleListDef v Ψ n ≤ (aux_decl_581 v Ψ N).restrictScalars ℚ := Submodule.span_le.mpr (by
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact Submodule.subset_span ⟨ℓ, by omega, rfl⟩)
  exact key hg

private theorem sum_mem_of_matrix_list_lem [Fintype κ] (E : Matrix κ κ ℚ) (ℓ : List κ) :
    derivationListDef_3 (fun i => ∑ b, (E i b : K) • v b) ℓ ∘ Ψ ∈ submoduleListDef v Ψ ℓ.length := by
  induction ℓ with
  | nil => exact Submodule.subset_span ⟨[], le_rfl, rfl⟩
  | cons i ℓ ih => exact mem_of_derivation_sum_lem_2 v Ψ _ (E i) (sum_eq_lem_245 v (E i)) ih

end AuxNs4866

section aux_decl_610
variable (𝒢 : Germ ℚ) {κ ν : Type} [Fintype ν] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)

omit [Fintype ν] in
private theorem lt_of_list_lem_5 {j n : ℕ}
    (hA : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, derivationListDef_3 v ℓ (Ψ l) ∈ 𝒢.z.A) (hn : n ≤ j)
    {g : ν → 𝒢.K} (hg : g ∈ submoduleListDef v Ψ n) :
    (∀ l, g l ∈ 𝒢.z.A) ∧ ∀ N, n < N → 𝒢.z.val ∘ g ∈ 𝒢.submoduleListDef_2 v Ψ N := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ℓ, hℓ, rfl⟩ := hx
    exact ⟨fun l => hA ℓ (hℓ.trans hn) l, fun N hN => Submodule.subset_span ⟨ℓ, by omega, rfl⟩⟩
  | zero =>
    refine ⟨fun _ => zero_mem _, fun N _ => ?_⟩
    have h0 : 𝒢.z.val ∘ (0 : ν → 𝒢.K) = 0 := funext fun _ => aux_sym_290 𝒢.z
    rw [h0]
    exact zero_mem _
  | add x y _ _ hx hy =>
    refine ⟨fun l => add_mem (hx.1 l) (hy.1 l), fun N hN => ?_⟩
    have h : 𝒢.z.val ∘ (x + y) = 𝒢.z.val ∘ x + 𝒢.z.val ∘ y :=
      funext fun l => aux_lem_530 𝒢.z (hx.1 l) (hy.1 l)
    rw [h]
    exact add_mem (hx.2 N hN) (hy.2 N hN)
  | smul r x _ hx =>
    have hr := aux_lem_304 𝒢 r
    have hm : ∀ l, (r • x) l = (r : 𝒢.K) * x l := fun l => by simp [Rat.smul_def]
    refine ⟨fun l => by rw [hm]; exact mul_mem hr.1 (hx.1 l), fun N hN => ?_⟩
    have h : 𝒢.z.val ∘ (r • x) = r • (𝒢.z.val ∘ x) := funext fun l => by
      rw [Function.comp_apply, hm, aux_lem_585 𝒢.z hr.1 (hx.1 l), hr.2]
      simp
    rw [h]
    exact Submodule.smul_mem _ r (hx.2 N hN)

private theorem matrix_mem_of_derivation_lem {N m : ℕ} (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ)
    (d : Derivation ℚ 𝒢.K 𝒢.K)
    (hQ : ∀ x ∈ aux_decl_581 v Ψ N, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b)
    (hb : ∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.submoduleListDef_2 v Ψ N)
    (h_step_11398 : ∀ i l, b i l ∈ 𝒢.z.A) (h_step_53798 : ∀ i l, d (b i l) ∈ 𝒢.z.A)
    {g : ν → 𝒢.K} (hg : g ∈ aux_decl_581 v Ψ N) (hgA : ∀ l, g l ∈ 𝒢.z.A) (h_step_53341 : ∀ l, d (g l) ∈ 𝒢.z.A) :
    𝒢.z.val ∘ (⇑d ∘ g) - (𝒢.z.val ∘ g) ᵥ*
      (Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i l => 𝒢.z.val (d (b i l))) ∈ 𝒢.submoduleListDef_2 v Ψ N := by
  obtain ⟨y, hy⟩ : ∃ y : Fin m → 𝒢.K, y = fun i => ∑ l, g l * (Q l i : 𝒢.K) := ⟨_, rfl⟩
  have h_step_31429 : ∀ l i, ((Q l i : ℤ) : 𝒢.K) ∈ 𝒢.z.A := fun _ _ => intCast_mem _ _
  have hyA : ∀ i, y i ∈ 𝒢.z.A := fun i => by
    rw [hy]
    exact sum_mem fun l _ => mul_mem (hgA l) (h_step_31429 l i)
  have hdy : ∀ i, d (y i) = ∑ l, (Q l i : 𝒢.K) * d (g l) := fun i => by
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, Derivation.map_intCast, smul_zero, zero_add, smul_eq_mul]
  have h_step_6305 : ∀ i, d (y i) ∈ 𝒢.z.A := fun i => by
    rw [hdy]
    exact sum_mem fun l _ => mul_mem (h_step_31429 l i) (h_step_53341 l)
  have hvy : ∀ i, 𝒢.z.val (y i) = ((𝒢.z.val ∘ g) ᵥ* Q.map ((↑) : ℤ → ℚ)) i := fun i => by
    rw [hy, sum_lem_4 𝒢.z _ _ fun l => mul_mem (hgA l) (h_step_31429 l i)]
    simp only [vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aux_lem_585 𝒢.z (hgA l) (h_step_31429 l i), aux_eq_lem_60]
  have hgl : ∀ l, g l = ∑ i, y i * b i l := fun l => by
    have h := congrFun (hQ g hg) l
    rw [hy]
    simpa [vecMul, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h
  have h_step_12338 : ∀ i l, y i * b i l ∈ 𝒢.z.A := fun i l => mul_mem (hyA i) (h_step_11398 i l)
  have h_step_24085 : ∀ i l, y i * d (b i l) + b i l * d (y i) ∈ 𝒢.z.A := fun i l =>
    add_mem (mul_mem (hyA i) (h_step_53798 i l)) (mul_mem (h_step_11398 i l) (h_step_6305 i))
  have h_step_4278 : ∀ l, 𝒢.z.val (d (g l)) =
      ∑ i, (𝒢.z.val (y i) * 𝒢.z.val (d (b i l)) + 𝒢.z.val (b i l) * 𝒢.z.val (d (y i))) :=
        fun l => by
    have h : d (g l) = ∑ i, (y i * d (b i l) + b i l * d (y i)) := by
      conv_lhs => rw [hgl l]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h, sum_lem_4 𝒢.z _ _ fun i => h_step_24085 i l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aux_lem_530 𝒢.z (mul_mem (hyA i) (h_step_53798 i l)) (mul_mem (h_step_11398 i l) (h_step_6305 i)),
      aux_lem_585 𝒢.z (hyA i) (h_step_53798 i l), aux_lem_585 𝒢.z (h_step_11398 i l) (h_step_6305 i)]
  have heq : 𝒢.z.val ∘ (⇑d ∘ g) - (𝒢.z.val ∘ g) ᵥ*
      (Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i l => 𝒢.z.val (d (b i l))) =
      ∑ i, 𝒢.z.val (d (y i)) • (𝒢.z.val ∘ b i) := by
    have hv' : (𝒢.z.val ∘ g) ᵥ* Q.map ((↑) : ℤ → ℚ) = fun i => 𝒢.z.val (y i) :=
      funext fun i => (hvy i).symm
    funext l
    rw [← vecMul_vecMul, hv']
    simp only [Pi.sub_apply, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h_step_4278 l]
    simp only [vecMul, dotProduct, Matrix.of_apply]
    rw [Finset.sum_add_distrib, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)

end aux_decl_610

private theorem sum_le_lem_370 {q : ℕ} [Fact q.Prime] {α : Type} (s : Finset α) (F : α → ℚ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ a ∈ s, (padicNorm q (F a) : ℝ) ≤ B) :
    (padicNorm q (∑ a ∈ s, F a) : ℝ) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc (padicNorm q (F a + ∑ x ∈ s, F x) : ℝ)
        ≤ max (padicNorm q (F a) : ℝ) (padicNorm q (∑ x ∈ s, F x) : ℝ) := by
          exact_mod_cast padicNorm.nonarchimedean
      _ ≤ B := max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem card_sum_le_of_derivation_lem (h_step_5568 : AuxNs4600) (𝒢 : Germ ℚ) (j : ℕ) {ι κ ν : Type}
    [Finite ι] [Fintype κ] [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ)
    (hf : ∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A)
    (hΨ : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, derivationListDef_3 v ℓ (Ψ l) ∈ 𝒢.z.A)
    (hch : ∀ i ≤ j, 𝒢.matrixCardSumDef f v Ψ i) (hε : 0 ≤ ε)
    (hE : ∀ i, AuxNs3116 w ε (𝒢.z.val ∘ f) ((E * 𝒢.aux_sym_6674 v f) i))
    (hM : ∀ l, aux_sym_5179 w (𝒢.z.val (Ψ l)) ≤ M) (ℓ : List κ) (hℓ : ℓ.length ≤ j) :
    ∃ x : ν → ℚ,
      x - 𝒢.z.val ∘ derivationListDef_3 (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.submoduleListDef_2 v Ψ ℓ.length ∧
        ∀ l, aux_sym_5179 w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length := by
  classical
  have := Fintype.ofFinite ι
  set e : κ → Derivation ℚ 𝒢.K 𝒢.K := fun i => ∑ b, (E i b : 𝒢.K) • v b with he
  induction ℓ with
  | nil =>
    refine ⟨𝒢.z.val ∘ Ψ, ?_, fun l => by simpa using hM l⟩
    have h0 : 𝒢.z.val ∘ Ψ - 𝒢.z.val ∘ derivationListDef_3 e [] ∘ Ψ = 0 := sub_self _
    rw [h0]
    exact zero_mem _
  | cons i aux_sym_3989 ih =>
    have hn : aux_sym_3989.length + 1 ≤ j := by simpa using hℓ
    obtain ⟨x', h_step_44152, h_step_33716⟩ := ih (by omega)
    obtain ⟨m, b, Q, hm, hQ, hb, hbf, h_step_8187⟩ := hch (aux_sym_3989.length + 1) hn w
    choose k c h_step_48542 using hbf
    have hd : ∀ y, e i y = ∑ a, (E i a : 𝒢.K) * v a y := sum_eq_lem_245 v (E i)
    have h_step_8698 : ∀ i' l, b i' l = f (k i' l) - c i' l := fun i' l => by
      rw [← (h_step_48542 i' l).1]; ring
    have h_step_11398 : ∀ i' l, b i' l ∈ 𝒢.z.A := fun i' l => by
      rw [h_step_8698]; exact sub_mem (hf _).1 (intCast_mem _ _)
    have h_step_15760 : ∀ k', e i (f k') ∈ 𝒢.z.A := fun k' => by
      rw [hd]; exact sum_mem fun a _ => mul_mem (aux_lem_304 𝒢 _).1 ((hf k').2.2 a)
    have hdb : ∀ i' l, e i (b i' l) = e i (f (k i' l)) := fun i' l => by
      rw [h_step_8698, map_sub, Derivation.map_intCast, sub_zero]
    have h_step_53798 : ∀ i' l, e i (b i' l) ∈ 𝒢.z.A := fun i' l => by rw [hdb]; exact h_step_15760 _
    have h_step_46748 : ∀ k', 𝒢.z.val (e i (f k')) = (E * 𝒢.aux_sym_6674 v f) i k' := fun k' => by
      rw [hd, sum_lem_4 𝒢.z _ _ fun a => mul_mem (aux_lem_304 𝒢 _).1 ((hf k').2.2 a),
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [aux_lem_585 𝒢.z (aux_lem_304 𝒢 _).1 ((hf k').2.2 a), (aux_lem_304 𝒢 _).2]
      rfl
    have h_step_16104 : ∀ i' l, 𝒢.z.val (e i (b i' l)) = (E * 𝒢.aux_sym_6674 v f) i (k i' l) := fun i' l => by
      rw [hdb, h_step_46748]
    set P : Matrix ν ν ℚ := Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i' l => 𝒢.z.val (e i (b i' l))
      with hP
    have key : ∀ n, n ≤ aux_sym_3989.length → ∀ g ∈ submoduleListDef v Ψ n,
        𝒢.z.val ∘ (⇑(e i) ∘ g) - (𝒢.z.val ∘ g) ᵥ* P ∈ 𝒢.submoduleListDef_2 v Ψ (aux_sym_3989.length + 1) ∧
          𝒢.z.val ∘ (⇑(e i) ∘ g) ∈ 𝒢.submoduleListDef_2 v Ψ (n + 2) := by
      intro n hnl g hg
      have aux_sym_4448 := mem_of_derivation_sum_lem_2 v Ψ (e i) (E i) hd hg
      have h_step_13826 := lt_of_list_lem_5 𝒢 v Ψ hΨ (by omega) hg
      have h_step_50469 := lt_of_list_lem_5 𝒢 v Ψ hΨ (by omega) aux_sym_4448
      exact ⟨matrix_mem_of_derivation_lem 𝒢 v Ψ (N := aux_sym_3989.length + 1) b Q (e i) hQ hb h_step_11398 h_step_53798
        (aux_mem_lem_2662 v Ψ (by omega) hg) h_step_13826.1 h_step_50469.1, h_step_50469.2 (n + 2) (by omega)⟩
    have aux_sym_5060 : 𝒢.submoduleListDef_2 v Ψ aux_sym_3989.length ≤
        (𝒢.submoduleListDef_2 v Ψ (aux_sym_3989.length + 1)).comap (Matrix.vecMulLinear P) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨h_step_54803, h_step_40308, rfl⟩
      have hk := key h_step_54803.length (by omega) _ (Submodule.subset_span ⟨h_step_54803, le_rfl, rfl⟩)
      simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.vecMulLinear_apply]
      rw [← sub_sub_cancel (𝒢.z.val ∘ (⇑(e i) ∘ (derivationListDef_3 v h_step_54803 ∘ Ψ)))
        ((𝒢.z.val ∘ (derivationListDef_3 v h_step_54803 ∘ Ψ)) ᵥ* P)]
      exact sub_mem (Submodule.span_mono (by
        rintro _ ⟨h_step_2559, h_step_41150, rfl⟩; exact ⟨h_step_2559, by omega, rfl⟩) hk.2) hk.1
    have hY := sum_mem_of_matrix_list_lem v Ψ E aux_sym_3989
    have h_step_51685 := (key aux_sym_3989.length le_rfl _ hY).1
    refine ⟨x' ᵥ* P, ?_, ?_⟩
    · have hsplit : x' ᵥ* P - 𝒢.z.val ∘ derivationListDef_3 e (i :: aux_sym_3989) ∘ Ψ =
          (x' - 𝒢.z.val ∘ derivationListDef_3 e aux_sym_3989 ∘ Ψ) ᵥ* P -
            (𝒢.z.val ∘ (⇑(e i) ∘ (derivationListDef_3 e aux_sym_3989 ∘ Ψ)) - (𝒢.z.val ∘ derivationListDef_3 e aux_sym_3989 ∘ Ψ) ᵥ* P) := by
        rw [Matrix.sub_vecMul]
        have : 𝒢.z.val ∘ derivationListDef_3 e (i :: aux_sym_3989) ∘ Ψ = 𝒢.z.val ∘ (⇑(e i) ∘ (derivationListDef_3 e aux_sym_3989 ∘ Ψ)) := rfl
        rw [this]
        abel
      rw [hsplit, List.length_cons]
      exact sub_mem (aux_sym_5060 h_step_44152) h_step_51685
    · intro l
      have hxl : (x' ᵥ* P) l =
          ∑ i', (∑ l', x' l' * (Q l' i' : ℚ)) * (E * 𝒢.aux_sym_6674 v f) i (k i' l) := by
        rw [hP, ← vecMul_vecMul]
        simp only [vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply, h_step_16104]
      have hball := fun i' => ((h_step_5568 ι (𝒢.z.val ∘ f) (fun k' => (hf k').2.1)).2 w ε _).1 (hE i)
        (k i' l) |>.1 (h_step_48542 i' l).2
      rw [hxl, List.length_cons]
      rcases w with _ | q
      ·
        simp only [aux_sym_5179, Option.elim] at h_step_33716 hball ⊢
        set B := M * ((card ν : ℝ) * ε) ^ aux_sym_3989.length with hB
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (h_step_33716 l)
        have h_step_40667 : ∀ i', |((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ)| ≤ B := fun i' => by
          have hQi : ∑ l', |((Q l' i' : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h_step_8187 rfl i'
          push_cast
          calc |∑ l', (x' l' : ℝ) * ((Q l' i' : ℤ) : ℝ)|
              ≤ ∑ l', |(x' l' : ℝ)| * |((Q l' i' : ℤ) : ℝ)| := by
                simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun l' => (x' l' : ℝ) *
                  ((Q l' i' : ℤ) : ℝ)) Finset.univ
            _ ≤ ∑ l', B * |((Q l' i' : ℤ) : ℝ)| :=
                Finset.sum_le_sum fun l' _ => mul_le_mul_of_nonneg_right (h_step_33716 l') (abs_nonneg _)
            _ = B * ∑ l', |((Q l' i' : ℤ) : ℝ)| := (Finset.mul_sum _ _ _).symm
            _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQi hB0
            _ = B := mul_one B
        rw [Rat.cast_sum]
        simp only [Rat.cast_mul]
        calc |∑ i', ((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ) * ((E * 𝒢.aux_sym_6674 v f) i (k i' l) : ℝ)|
            ≤ ∑ i', |((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ)| *
                |((E * 𝒢.aux_sym_6674 v f) i (k i' l) : ℝ)| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i' =>
                ((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ) * ((E * 𝒢.aux_sym_6674 v f) i (k i' l) : ℝ))
                Finset.univ
          _ ≤ ∑ _i' : Fin m, B * ε :=
              Finset.sum_le_sum fun i' _ => mul_le_mul (h_step_40667 i') (hball i') (abs_nonneg _) hB0
          _ = m * (B * ε) := by simp
          _ ≤ card ν * (B * ε) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hB0 hε)
          _ = M * ((card ν : ℝ) * ε) ^ (aux_sym_3989.length + 1) := by rw [hB]; ring
      ·
        have : Fact (q : ℕ).Prime := ⟨q.2⟩
        simp only [aux_sym_5179, Option.elim, one_pow, mul_one] at h_step_33716 hball ⊢
        have aux_sym_7333 : 0 ≤ M := le_trans (by exact_mod_cast padicNorm.nonneg _) (h_step_33716 l)
        refine sum_le_lem_370 _ _ aux_sym_7333 fun i' _ => ?_
        rw [padicNorm.mul, Rat.cast_mul]
        refine le_trans (mul_le_mul ?_ (hball i') (by exact_mod_cast padicNorm.nonneg _) aux_sym_7333)
          (mul_one M).le
        refine sum_le_lem_370 _ _ aux_sym_7333 fun l' _ => ?_
        rw [padicNorm.mul, Rat.cast_mul]
        calc ((padicNorm q (x' l') : ℚ) : ℝ) * ((padicNorm q (Q l' i' : ℚ) : ℚ) : ℝ) ≤ M * 1 :=
              mul_le_mul (h_step_33716 l') (by exact_mod_cast padicNorm.of_int _)
                (by exact_mod_cast padicNorm.nonneg _) aux_sym_7333
          _ = M := mul_one M

public theorem aux_lem_11396 : auxDef_342 := by
  intro _ h_step_5568 𝒢 j ι κ ν _ _ _ _ f v Ψ E w ε M hf hΨ hch hε hE hM ℓ hℓ
  exact card_sum_le_of_derivation_lem h_step_5568 𝒢 j f v Ψ E w ε M hf hΨ hch hε hE hM ℓ hℓ

end aux_sym_5167.V.AuxNs1303
