module
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleDefs2
public import Proofs.Polynomial.PolyRingHomFinset4
public import Proofs.IntermediateField.IntermediateFieldPolyTrace5
public import Proofs.IntermediateField.IntermediateFieldPolySubmodule6

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {φ k : Type} [Field k] [IsAlgClosed k]

def AuxNs6733.sumDef_156 (c : AuxNs6733 s φ) (p : ℕ) (f : φ) (l : Fin (auxDef_6044 s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (auxDef_6044 s.σ.g 4)) (i : auxDef_13761 s.σ.g) : auxDef_12251 s.σ.g → ℕ :=
  ∑ n, Pi.single (s.auxDef_2542 (τ n)) 1 + Pi.single (.inl i) 1 + Pi.single (.inr true) (p - 1) +
    fun j => p * c.aux_sym_10904 f l j

theorem AuxNs6733.card_sum_le_lem (c : AuxNs6733 s φ) (p : ℕ) (f : φ) (l : Fin (auxDef_6044 s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (auxDef_6044 s.σ.g 4)) (i : auxDef_13761 s.σ.g) :
    ∑ j, c.sumDef_156 p f l τ i j ≤ m + 1 + p + p * (Fintype.card (auxDef_12251 s.σ.g) * s.auxDef_3911) := by
  have h_step_13455 : ∀ (a : auxDef_12251 s.σ.g) (v : ℕ), ∑ j, (Pi.single a v : auxDef_12251 s.σ.g → ℕ) j = v :=
    fun a v => by simp [Pi.single_apply]
  have h_step_41390 : ∑ j, p * (c.aux_sym_10904 f l j : ℕ) ≤ p * (Fintype.card (auxDef_12251 s.σ.g) * s.auxDef_3911) := by
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun j _ => (c.aux_sym_10904 f l j).isLt.le).trans ?_)
    simp
  simp only [AuxNs6733.sumDef_156, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [h_step_13455, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have : p - 1 ≤ p := Nat.sub_le p 1
  linarith

private theorem prod_eq_lem_85 {ι M : Type} [Fintype ι] [DecidableEq ι] [CommMonoid M] (u : ι → M) (a : ι)
    (n : ℕ) : ∏ j, u j ^ (Pi.single a n : ι → ℕ) j = u a ^ n := by
  simp [Pi.single_apply, pow_ite]

omit [IsAlgClosed k] in
private theorem trace_alg_hom_lem {K : Type} [Field K] [Algebra k K] {T w : K} {Q : k[X]}
    (hQ : Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) Q) (a : k) :
    Algebra.trace k⟮T⟯ K (algebraMap k K a * w) = aeval (AdjoinSimple.gen k T) (a • Q) := by
  rw [← Algebra.smul_def, LinearMap.map_smul_of_tower, hQ, map_smul]

namespace AuxNs1784

variable (t : AuxNs1784 s φ k) (c : AuxNs6733 s φ) (C : aux_decl_720 t.base.core)

abbrev auxDef_5818 (a : Fin (auxDef_6044 s.σ.g 4)) : C.K :=
  t.base.auxDef_1122 C ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩

def auxDef_13458 (f : φ) : aux_sym_360 k C.K → C.K :=
  ∑ l, (t.base.aux_sym_7085 * t.base.aux_sym_4614 ^ (8 * c.ε f) * t.M f l) •
    auxDef_7009 k C.ξ 4 (t.base.auxDef_5747 C (c.line f l))
      (t.base.auxDef_12983 C (c.line f l) ^ 4 *
        ∏ j, t.base.aux_decl_524 C (t.classes.scale f) (c.line f l) j ^ (c.aux_sym_10904 f l j : ℕ)) (c.index f l)

variable {t c} (h : t.AuxNs5487 c)
include h

omit [IsAlgClosed k] in
private theorem AuxNs5487.aux_ne_zero_lem_1002 : t.base.aux_sym_4614 ≠ 0 :=
  right_ne_zero_of_mul_eq_one h.base.fld_2027

omit [IsAlgClosed k] in
private theorem AuxNs5487.aux_eq_lem_15329 (n : ℕ) : t.base.q ^ n * t.base.aux_sym_4614 ^ n = 1 := by
  rw [← mul_pow, h.base.fld_2027, one_pow]

omit [IsAlgClosed k] in
private theorem AuxNs5487.aux_ne_zero_lem_739 (f : φ) (a : Fin (auxDef_6044 s.σ.g 4)) :
    t.classes.scale f (s.auxDef_2542 a) ≠ 0 := fun h0 =>
  pow_ne_zero (8 * c.ε f) h.aux_ne_zero_lem_1002 (by rw [← h.fld_1056 f a, h0, mul_zero])

private theorem AuxNs5487.coeff_prod_lem (f : φ) (l a : Fin (auxDef_6044 s.σ.g 4)) :
    sumDef_32 k C.ξ (t.auxDef_5818 C a • auxDef_7009 k C.ξ 4 (t.base.auxDef_5747 C (c.line f l))
      (t.base.auxDef_12983 C (c.line f l) ^ 4 *
        ∏ j, t.base.aux_decl_524 C (t.classes.scale f) (c.line f l) j ^ (c.aux_sym_10904 f l j : ℕ)) (c.index f l)) =
      (t.classes.scale f (s.auxDef_2542 a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.aux_sym_9169 f l a)).coeff (c.index f l) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.aux_decl_524 C sc η
  set T := t.base.auxDef_5747 C η
  set μ := t.base.auxDef_12983 C η
  have hx := t.base.aux_lem_20657 C
  have hT : auxDef_12956 k T := h.base.aux_lem_22042 C η
  have hD : aux_sym_1376 k C.ξ T ≠ 0 := (aux_iff_lem_1412 hx).1 hT
  have aux_sym_9897 := h.aux_ne_zero_lem_739 f a
  have hu : u (s.auxDef_2542 a) * aux_sym_1376 k C.ξ T ^ 4 =
      algebraMap k C.K (sc (s.auxDef_2542 a)) * t.auxDef_5818 C a * μ ^ 4 :=
    h.base.alg_hom_lem_179 C sc η _
  have hH : Algebra.trace k⟮T⟯ C.K (∏ j, u j ^ (c.aux_sym_9169 f l a j : ℕ)) =
      aeval (AdjoinSimple.gen k T) ((t.classes.table f η).τ (c.aux_sym_9169 f l a)) :=
    (h.base.aux_lem_15905 C (h.classes f η (c.aux_sym_1865 f l))).trace (c.aux_sym_9169 f l a)
  have aux_sym_8200 : ∏ j, u j ^ (c.aux_sym_9169 f l a j : ℕ) = u (s.auxDef_2542 a) * ∏ j, u j ^ (c.aux_sym_10904 f l j : ℕ) := by
    simp_rw [c.fld_1461, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, mul_comm]
  have he : t.auxDef_5818 C a / aux_sym_1376 k C.ξ T ^ 4 * (μ ^ 4 * ∏ j, u j ^ (c.aux_sym_10904 f l j : ℕ)) =
      algebraMap k C.K (sc (s.auxDef_2542 a))⁻¹ * ∏ j, u j ^ (c.aux_sym_9169 f l a j : ℕ) := by
    rw [aux_sym_8200, map_inv₀]
    have h_step_31198 : algebraMap k C.K (sc (s.auxDef_2542 a)) ≠ 0 := (_root_.map_ne_zero _).2 aux_sym_9897
    field_simp
    linear_combination (-(∏ j, u j ^ (c.aux_sym_10904 f l j : ℕ))) * hu
  rw [coeff_eq_of_poly_trace_lem_3 hx hT (h' := t.auxDef_5818 C a / aux_sym_1376 k C.ξ T ^ 4)
    (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm (by rw [he]; exact trace_alg_hom_lem hH _),
    coeff_smul, smul_eq_mul]

theorem AuxNs5487.aux_eq_lem_413 (f : φ) :
    AuxNs4556 k C.ξ (t.auxDef_5818 C) (fun a => if a = c.pivot then 1 else 0) (t.auxDef_13458 c C f) := by
  have hx := t.base.aux_lem_20657 C
  refine ⟨Submodule.sum_mem _ fun l _ => aux_mem_lem_316 (aux_mem_lem_995 _ _ _ _ _) _, fun a => ?_⟩
  rw [AuxNs1784.auxDef_13458, sum_eq_lem_317 hx (fun l => aux_mem_lem_995 _ _ _ _ _)]
  simp_rw [h.coeff_prod_lem C f]
  have aux_sym_9897 := h.aux_ne_zero_lem_739 f a
  have e : ∀ l, t.base.aux_sym_7085 * t.base.aux_sym_4614 ^ (8 * c.ε f) * t.M f l *
      ((t.classes.scale f (s.auxDef_2542 a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.aux_sym_9169 f l a)).coeff (c.index f l)) =
      t.base.aux_sym_7085 * t.base.aux_sym_4614 ^ (8 * c.ε f) * (t.classes.scale f (s.auxDef_2542 a))⁻¹ *
        (t.M f l * ((t.classes.table f (c.line f l)).τ (c.aux_sym_9169 f l a)).coeff (c.index f l)) := fun l => by ring
  simp_rw [e]
  rw [← Finset.mul_sum, h.dual f a]
  split_ifs
  · calc _ = (t.base.U * t.base.aux_sym_7085) * (t.base.q ^ (8 * c.ε f) * t.base.aux_sym_4614 ^ (8 * c.ε f)) *
          (t.classes.scale f (s.auxDef_2542 a) * (t.classes.scale f (s.auxDef_2542 a))⁻¹) := by ring
      _ = 1 := by rw [h.base.fld_1939, h.aux_eq_lem_15329, mul_inv_cancel₀ aux_sym_9897, one_mul, one_mul]
  · rw [mul_zero]

private theorem AuxNs5487.coeff_prod_of_poly_lem {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ)
    (l : Fin (auxDef_6044 s.σ.g 4)) {m : ℕ} (τ : Fin m → Fin (auxDef_6044 s.σ.g 4)) (i : auxDef_13761 s.σ.g)
    (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9) (hm : 4 * m + i.1.1 + p = p * 4 + 1) {Q : k[X]}
    (hQ : Algebra.trace k⟮t.base.auxDef_5747 C (c.line f l)⟯ C.K
        (∏ j, t.base.aux_decl_524 C (t.classes.scale f) (c.line f l) j ^ c.sumDef_156 p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.auxDef_5747 C (c.line f l))) Q) :
    sumDef_32 k C.ξ (((∏ n, t.auxDef_5818 C (τ n)) * t.base.auxDef_1122 C i) •
        auxDef_7009 k C.ξ 4 (t.base.auxDef_5747 C (c.line f l))
          (t.base.auxDef_12983 C (c.line f l) ^ 4 *
            ∏ j, t.base.aux_decl_524 C (t.classes.scale f) (c.line f l) j ^ (c.aux_sym_10904 f l j : ℕ)) (c.index f l) ^ p) =
      (∏ n, t.θ f (τ n)) * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) *
        Q.coeff (p * (c.index f l + 1) - 1) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.aux_decl_524 C sc η
  set T := t.base.auxDef_5747 C η
  set μ := t.base.auxDef_12983 C η
  set E := ∏ j, u j ^ (c.aux_sym_10904 f l j : ℕ)
  set a := algebraMap k C.K
  have hx := t.base.aux_lem_20657 C
  have hT : auxDef_12956 k T := h.base.aux_lem_22042 C η
  have hD : aux_sym_1376 k C.ξ T ≠ 0 := (aux_iff_lem_1412 hx).1 hT
  have hμ0 : μ ≠ 0 := h.base.aux_ne_zero_lem_1174 C η
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_step_5414 : ∀ b, t.auxDef_5818 C b * μ ^ 4 =
      a (t.θ f b * t.base.q ^ (8 * c.ε f)) * u (s.auxDef_2542 b) * aux_sym_1376 k C.ξ T ^ 4 := by
    intro b
    have hb : u (s.auxDef_2542 b) * aux_sym_1376 k C.ξ T ^ 4 = a (sc (s.auxDef_2542 b)) * t.auxDef_5818 C b * μ ^ 4 :=
      h.base.alg_hom_lem_179 C sc η _
    have key : t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.auxDef_2542 b) = 1 := by
      have h2 : t.θ f b * sc (s.auxDef_2542 b) = t.base.aux_sym_4614 ^ (8 * c.ε f) := h.fld_1056 f b
      rw [mul_right_comm, h2, mul_comm, h.aux_eq_lem_15329]
    calc t.auxDef_5818 C b * μ ^ 4 =
          a (t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.auxDef_2542 b)) * t.auxDef_5818 C b * μ ^ 4 := by
          rw [key, map_one, one_mul]
      _ = a (t.θ f b * t.base.q ^ (8 * c.ε f)) * (a (sc (s.auxDef_2542 b)) * t.auxDef_5818 C b * μ ^ 4) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have haux : t.base.auxDef_1122 C i * μ ^ i.1.1 =
      a (t.base.q ^ (c.A * c.ε f)) * u (.inl i) * aux_sym_1376 k C.ξ T ^ i.1.1 := by
    have hb : u (.inl i) * aux_sym_1376 k C.ξ T ^ i.1.1 = a (sc (.inl i)) * t.base.auxDef_1122 C i * μ ^ i.1.1 :=
      h.base.alg_hom_lem_179 C sc η i
    have key : t.base.q ^ (c.A * c.ε f) * sc (.inl i) = 1 := by
      have h2 : sc (.inl i) = t.base.aux_sym_4614 ^ (c.A * c.ε f) := h.fld_1550 f i hi hi'
      rw [h2, h.aux_eq_lem_15329]
    calc t.base.auxDef_1122 C i * μ ^ i.1.1 =
          a (t.base.q ^ (c.A * c.ε f) * sc (.inl i)) * t.base.auxDef_1122 C i * μ ^ i.1.1 := by
          rw [key, map_one, one_mul]
      _ = a (t.base.q ^ (c.A * c.ε f)) * (a (sc (.inl i)) * t.base.auxDef_1122 C i * μ ^ i.1.1) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have aux_sym_8200 : (∏ n, t.auxDef_5818 C (τ n)) * μ ^ (4 * m) =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * (∏ n, u (s.auxDef_2542 (τ n))) *
        aux_sym_1376 k C.ξ T ^ (4 * m) := by
    have e : ∀ z : C.K, z ^ (4 * m) = ∏ _n : Fin m, z ^ 4 := fun z => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have eq : (t.base.q ^ (8 * c.ε f)) ^ m = ∏ _n : Fin m, t.base.q ^ (8 * c.ε f) := by simp
    rw [e, e, eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, map_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n _ => by rw [h_step_5414, map_mul]
  have h_step_53620 : u (.inr true) = μ := by
    have h1 : u (.inr true) = a (sc (.inr true)) * μ := t.base.alg_hom_eq_lem_357 C sc η
    have h2 : sc (.inr true) = 1 := h.fld_1469 f
    rw [h1, h2, map_one, one_mul]
  have hW : ∏ j, u j ^ c.sumDef_156 p f l τ i j =
      (∏ n, u (s.auxDef_2542 (τ n))) * u (.inl i) * μ ^ (p - 1) * E ^ p := by
    simp only [AuxNs6733.sumDef_156, Pi.add_apply, pow_add, Finset.prod_mul_distrib, Finset.sum_apply]
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
    simp_rw [prod_eq_lem_85, pow_one, h_step_53620, pow_mul', Finset.prod_pow]
    rfl
  have h_step_7688 : (∏ n, t.auxDef_5818 C (τ n)) * t.base.auxDef_1122 C i * (μ ^ 4 * E) ^ p =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * a (t.base.q ^ (c.A * c.ε f)) *
        (∏ j, u j ^ c.sumDef_156 p f l τ i j) * aux_sym_1376 k C.ξ T ^ (4 * m + i.1.1) := by
    apply mul_right_cancel₀ (pow_ne_zero (4 * m + i.1.1) hμ0)
    have hμp : (μ ^ 4) ^ p = μ ^ (p - 1) * μ ^ (4 * m + i.1.1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have aux_sym_8077 : ∀ z : C.K, z ^ (4 * m + i.1.1) = z ^ (4 * m) * z ^ i.1.1 := fun z => pow_add _ _ _
    rw [hW, mul_pow, hμp, aux_sym_8077 μ, aux_sym_8077 (aux_sym_1376 k C.ξ T)]
    linear_combination (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * t.base.auxDef_1122 C i * μ ^ i.1.1) *
        aux_sym_8200 +
      (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) *
        (∏ n, u (s.auxDef_2542 (τ n))) * aux_sym_1376 k C.ξ T ^ (4 * m)) * haux
  have hQ' : Algebra.trace k⟮T⟯ C.K ((∏ n, t.auxDef_5818 C (τ n)) * t.base.auxDef_1122 C i /
      aux_sym_1376 k C.ξ T ^ (4 * m + i.1.1) * (μ ^ 4 * E) ^ p) =
      aeval (AdjoinSimple.gen k T)
        (((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) • Q) := by
    rw [div_mul_eq_mul_div, h_step_7688, mul_div_cancel_right₀ _ (pow_ne_zero _ hD), ← map_mul]
    exact trace_alg_hom_lem hQ _
  rw [coeff_eq_of_poly_trace_lem p hx hT hm (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm hQ', coeff_smul,
    smul_eq_mul]
  ring

theorem AuxNs5487.coeff_sum_of_poly_lem_2 {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ) {m r : ℕ}
    (τ : Fin m → Fin (auxDef_6044 s.σ.g 4)) (i : auxDef_13761 s.σ.g) (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9)
    (hm : 4 * m + i.1.1 + p = p * 4 + 1) (hr : 8 * p = 8 * m + c.A + p + r)
    {Q : Fin (auxDef_6044 s.σ.g 4) → k[X]}
    (hQ : ∀ l, Algebra.trace k⟮t.base.auxDef_5747 C (c.line f l)⟯ C.K
        (∏ j, t.base.aux_decl_524 C (t.classes.scale f) (c.line f l) j ^ c.sumDef_156 p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.auxDef_5747 C (c.line f l))) (Q l)) :
    sumDef_32 k C.ξ (((∏ n, t.auxDef_5818 C (τ n)) * t.base.auxDef_1122 C i) • t.auxDef_13458 c C f ^ p) =
      t.aux_sym_199 c f ^ p * ((t.base.aux_sym_4614 ^ c.ε f) ^ r * (∏ n, t.θ f (τ n)) *
        ∑ l, t.M f l ^ p * (Q l).coeff (p * (c.index f l + 1) - 1)) := by
  have hx := t.base.aux_lem_20657 C
  have key : (t.base.aux_sym_4614 ^ (8 * c.ε f)) ^ p * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) =
      (t.base.aux_sym_4614 ^ c.ε f) ^ p * (t.base.aux_sym_4614 ^ c.ε f) ^ r := by
    have e1 : (t.base.aux_sym_4614 ^ (8 * c.ε f)) ^ p =
        t.base.aux_sym_4614 ^ (c.ε f * (8 * m + c.A)) * ((t.base.aux_sym_4614 ^ c.ε f) ^ p * (t.base.aux_sym_4614 ^ c.ε f) ^ r) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      calc 8 * c.ε f * p = c.ε f * (8 * p) := by ring
        _ = _ := by rw [hr]; ring
    have e2 : (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f) = t.base.q ^ (c.ε f * (8 * m + c.A)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e1, e2]
    linear_combination ((t.base.aux_sym_4614 ^ c.ε f) ^ p * (t.base.aux_sym_4614 ^ c.ε f) ^ r) *
      h.aux_eq_lem_15329 (c.ε f * (8 * m + c.A))
  rw [AuxNs1784.auxDef_13458, sum_eq_lem_440 p hx (fun l => aux_mem_lem_995 _ _ _ _ _), AuxNs1784.aux_sym_199,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h.coeff_prod_of_poly_lem C f l τ i hi hi' hm (hQ l)]
  linear_combination (t.base.aux_sym_7085 ^ p * t.M f l ^ p * (∏ n, t.θ f (τ n)) *
    (Q l).coeff (p * (c.index f l + 1) - 1)) * key

end AuxNs1784

end aux_sym_5167.aux_sym_3096
