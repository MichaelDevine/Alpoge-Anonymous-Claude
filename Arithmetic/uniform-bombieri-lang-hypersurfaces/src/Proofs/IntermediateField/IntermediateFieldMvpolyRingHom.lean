import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly6
set_option autoImplicit false

namespace aux_sym_10004.C
open AuxNs MvPolynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]
abbrev aux_sym_7932 (K : Type) [Field K] : Type := AlgebraicClosure K
def up {ι : Type} (x : ι → K) : ι → aux_sym_7932 K := fun i => algebraMap K _ (x i)
def aux_sym_6157 (P : aux_sym_3628 (aux_sym_7932 K) 2) (σ : aux_sym_7932 K ≃ₐ[K] aux_sym_7932 K) (τ : P.Φ →+* P.Φ) : Prop :=
  (∀ a, τ (algebraMap (aux_sym_7932 K) P.Φ a) = algebraMap (aux_sym_7932 K) P.Φ (σ a)) ∧ ∀ j, τ (P.y j) = P.y j
def aux_sym_7622 (P : aux_sym_3628 (aux_sym_7932 K) 2) : Prop := ∀ σ, ∃ τ, aux_sym_6157 P σ τ
def aux_sym_34 (P : aux_sym_3628 (aux_sym_7932 K) 2) (v : aux_sym_9762 (aux_sym_7932 K) P.Φ) : Prop := ∀ σ τ, aux_sym_6157 P σ τ → ∀ u, v.aux_sym_61 (τ u) = v.aux_sym_61 u
def AuxNs165 (P : aux_sym_3628 (aux_sym_7932 K) 2) (O : aux_sym_9762 (aux_sym_7932 K) P.Φ) (x : P.Φ) : Prop := aux_sym_567 O x ∧ ∀ σ τ, aux_sym_6157 P σ τ → τ x = x
def Val (P : aux_sym_3628 (aux_sym_7932 K) 2) (x : P.Φ) (v : aux_sym_9762 (aux_sym_7932 K) P.Φ) (c : K) : Prop :=
  v.aux_sym_10637 (x - algebraMap (aux_sym_7932 K) P.Φ (algebraMap K _ c)) 1
variable {P P' : aux_sym_3628 (aux_sym_7932 K) 2} {σ : aux_sym_7932 K ≃ₐ[K] aux_sym_7932 K} {τ : P.Φ →+* P.Φ} {v O : aux_sym_9762 (aux_sym_7932 K) P.Φ} {x : P.Φ}

section
omit [CharZero K]
theorem mem_of_alg_hom_subfield_lem_3 (S : Subfield P.Φ) (h1 : ∀ a, algebraMap (aux_sym_7932 K) P.Φ a ∈ S) (h2 : ∀ j, P.y j ∈ S) (u : P.Φ) : u ∈ S :=
  (IntermediateField.adjoin_le_iff (T := S.toIntermediateField h1)).2 (Set.range_subset_iff.2 h2) (P.gen.ge trivial)
theorem aux_sym_6157.aux_lem_245 (h : aux_sym_6157 P σ τ) : Function.Surjective τ :=
  mem_of_alg_hom_subfield_lem_3 τ.fieldRange (fun a => ⟨_, (h.1 _).trans (congrArg _ (σ.apply_symm_apply a))⟩) fun j => ⟨_, h.2 j⟩
def aux_sym_6157.aux_sym_68 (h : aux_sym_6157 P σ τ) (v : aux_sym_9762 (aux_sym_7932 K) P.Φ) : aux_sym_9762 (aux_sym_7932 K) P.Φ :=
  ⟨v.val.comap τ, v.surj.comp h.aux_lem_245, fun c hc => (congrArg v.val (h.1 c)).trans (v.const _ ((map_ne_zero σ).2 hc))⟩
theorem aux_sym_34.aux_decl_218 (h : aux_sym_34 P v) (t : aux_sym_6157 P σ τ) (u : P.Φ) (n : ℤ) : v.aux_sym_10637 (τ u) n ↔ v.aux_sym_10637 u n := by
  rw [v.aux_sym_6017, v.aux_sym_6017, h σ τ t, map_eq_zero]
theorem aux_sym_6157.aeval (h : aux_sym_6157 P σ τ) (F : MvPolynomial (Fin 3) K) :
    τ (aeval P.y (map (algebraMap K (aux_sym_7932 K)) F)) = aeval P.y (map (algebraMap K (aux_sym_7932 K)) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, h.1, σ.commutes]
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h.2]
theorem aux_lem_11789 {p : Fin 3 → K} (h : v.AuxNs4442 P.y (up p)) (u : ∀ w : aux_sym_9762 (aux_sym_7932 K) P.Φ, w.AuxNs4442 P.y (up p) → w = v) :
    aux_sym_34 P v := fun σ τ t a => by
  obtain ⟨h0, c, hc⟩ := h
  obtain ⟨c, rfl⟩ := t.aux_lem_245 c
  refine congrArg (aux_sym_9762.aux_sym_61 · a) (u (t.aux_sym_68 v) ⟨h0, c, fun i => ?_⟩)
  change v.aux_sym_10637 (τ _) 1
  rw [map_sub, map_mul, t.1, t.2, up, σ.commutes]
  exact hc i
theorem aux_lem_823 {c c' : aux_sym_7932 K} (h : v.aux_sym_10637 (x - algebraMap _ P.Φ c) 1) (h' : v.aux_sym_10637 (x - algebraMap _ P.Φ c') 1) : c = c' := by
  have h1 := h'.aux_sym_60 h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.alg_hom_iff_lem_12, sub_eq_zero] at h1
end

theorem of_finset_card_lem_13 {ι : Type} (t : Finset ι) (p : ι → Fin 3 → K) (ht : P.e * P.e < t.card)
    (hx : ∀ i j, ∀ c : aux_sym_7932 K, up (p i) = c • up (p j) → i = j)
    (h : ∀ j ∈ t, ∃ v : aux_sym_9762 (aux_sym_7932 K) P.Φ, v.AuxNs4442 P.y (up (p j))) : aux_sym_7622 P := fun σ => by
  obtain ⟨τ, a, b⟩ := hom P ((algebraMap _ P.Φ).comp (σ : aux_sym_7932 K →+* aux_sym_7932 K)) P.y (by
    rw [← eval₂_map]
    refine aeval_eq_zero_of_finset_card_lem_2 P (P.aux_lem_14657.2.map _) t _ ht hx fun j hj => ⟨?_, h j hj⟩
    obtain ⟨v, aux_sym_6589⟩ := h j hj
    have h1 := (aux_sym_6589.aux_iff_lem_1017 P.aux_lem_14657.2).1 ((aux_sym_9762.aux_iff_lem_1017 P.aux_lem_14657.2).2 (by
      rw [(P.aux_iff_lem_739 P.aux_lem_14657.2).2 dvd_rfl]; exact v.aux_sym_9741 _))
    have h2 := MvPolynomial.map_eval (σ : aux_sym_7932 K →+* aux_sym_7932 K) (up (p j)) P.H
    rw [h1, map_zero, show (σ : aux_sym_7932 K →+* aux_sym_7932 K) ∘ up (p j) = up (p j) from funext fun i => σ.commutes _] at h2
    exact h2.symm) fun c x => aux_lem_24133 P c fun j => σ (x j)
  exact ⟨τ, a, fun j => by rw [b, P.one, inv_one, one_mul]⟩

theorem aux_lem_2543 (hO : aux_sym_34 P O) (h : aux_sym_567 O x) {m : ℕ} (hm : -(m : ℤ) ≤ O.aux_sym_61 x) (S : Finset (aux_sym_9762 (aux_sym_7932 K) P.Φ))
    (hS : O ∉ S) (hn : m * 1 < S.card) (hF : ∀ v ∈ S, aux_sym_34 P v) : ∃ x', AuxNs165 P O x' ∧ -(m : ℤ) ≤ O.aux_sym_61 x' := by
  obtain ⟨V, h1, h2⟩ := h.aux_decl_413 hm S hS hn
  obtain ⟨c₀, a₀, c₁, a₁, ne⟩ := Finset.one_lt_card.1 h1
  obtain ⟨v₀, b₀, e₀⟩ := h2 c₀ a₀
  obtain ⟨v₁, b₁, e₁⟩ := h2 c₁ a₁
  have d := sub_ne_zero.2 ne.symm
  obtain ⟨h3, h4⟩ := h.aux_sym_3151 (inv_ne_zero d) (-((c₁ - c₀)⁻¹ * c₀))
  have ev : ∀ {v : aux_sym_9762 (aux_sym_7932 K) P.Φ} {x : P.Φ} {c : aux_sym_7932 K} (α β : aux_sym_7932 K), v.aux_sym_10637 (x - algebraMap _ P.Φ c) 1 →
      v.aux_sym_10637 (α • x + algebraMap _ P.Φ β - algebraMap _ P.Φ (α * c + β)) 1 := fun α β e => by
    convert e.smul α using 1
    simp only [Algebra.smul_def, map_add, map_mul]
    ring
  have f₀ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₀
  have f₁ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₁
  rw [add_neg_cancel] at f₀
  rw [← sub_eq_add_neg (_ * c₁), ← mul_sub, inv_mul_cancel₀ d] at f₁
  refine ⟨_, ⟨h3, fun σ τ t => ?_⟩, h4.symm ▸ hm⟩
  generalize (c₁ - c₀)⁻¹ • x + algebraMap _ P.Φ (-((c₁ - c₀)⁻¹ * c₀)) = y at h3 f₀ f₁
  obtain ⟨α, β, e⟩ := h3.aux_sym_378 (a := τ y) (fun v aux_sym_6589 => h3.reg (t.aux_sym_68 v) fun e => aux_sym_6589 (aux_sym_9762.aux_eq_lem_154 fun u hu => by
    obtain ⟨u, rfl⟩ := t.aux_lem_245 u
    rw [hO.aux_decl_218 t, ← e]
    exact hu)) (hO σ τ t y).ge
  have g₀ := ((hF _ b₀).aux_decl_218 t _ _).2 f₀
  have g₁ := ((hF _ b₁).aux_decl_218 t _ _).2 f₁
  rw [map_sub, t.1, e] at g₀ g₁
  have k₀ := aux_lem_823 g₀ (ev α β f₀)
  have k₁ := aux_lem_823 g₁ (ev α β f₁)
  rw [map_zero, mul_zero, zero_add] at k₀
  rw [map_one, mul_one, ← k₀, add_zero] at k₁
  rw [e, ← k₀, ← k₁, one_smul, map_zero, add_zero]

theorem AuxNs165.val (h : AuxNs165 P O x) (d : aux_sym_7622 P) (aux_sym_6589 : aux_sym_34 P v) {c : aux_sym_7932 K} (e : v.aux_sym_10637 (x - algebraMap _ P.Φ c) 1) :
    ∃ a, algebraMap K _ a = c := (InfiniteGalois.mem_range_algebraMap_iff_fixed c).2 fun σ => by
  obtain ⟨τ, t⟩ := d σ
  have h1 := (aux_sym_6589.aux_decl_218 t _ _).2 e
  rw [map_sub, t.1, h.2 σ τ t] at h1
  exact aux_lem_823 h1 e

variable {f : AuxNs.aux_sym_328 (aux_sym_7932 K) 2} (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (aux_sym_7932 K)) F) (o : Over f P' P)
include hf
omit [CharZero K] in
theorem aux_lem_290 {τ' : P'.Φ →+* P'.Φ} (t' : aux_sym_6157 P' σ τ') (t : aux_sym_6157 P σ τ) (u : P.Φ) : τ' (o.φ u) = o.φ (τ u) := by
  have h1 : ∀ i, τ' (f.aux_sym_387 P'.y i) = f.aux_sym_387 P'.y i := fun i => by
    obtain ⟨F, e⟩ := hf i
    rw [AuxNs.aux_sym_328.aux_sym_387, e]
    exact t'.aeval F
  have h2 := eq_inv_of_mul_eq_one_left ((o.eq P.b).symm.trans (by rw [P.one, map_one]))
  refine mem_of_alg_hom_subfield_lem_3 (RingHom.eqLocusField (τ'.comp o.φ) ((o.φ : P.Φ →+* P'.Φ).comp τ)) (fun a => ?_) (fun j => ?_) u
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.1, o.φ.commutes, o.φ.commutes, t'.1]
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.2, o.eq, h2, map_mul, map_inv₀, h1, h1]
theorem aux_sym_34.aux_sym_81 (d : aux_sym_7622 P') {w : aux_sym_9762 (aux_sym_7932 K) P'.Φ} (h : aux_sym_34 P' w) : aux_sym_34 P (aux_sym_81 o.φ w) := fun σ τ t u => by
  obtain ⟨τ', t'⟩ := d σ
  have h1 := h σ τ' t' (o.φ u)
  rw [aux_lem_290 hf o t' t, aux_eq_lem_12350, aux_eq_lem_12350] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (lt_of_alg_hom_lem_26 _ _).ne') h1

theorem aux_sym_18 (d' : aux_sym_7622 P') (d : aux_sym_7622 P) {O : aux_sym_9762 (aux_sym_7932 K) P'.Φ} {x : P'.Φ} {z : P.Φ} (h : AuxNs165 P' O x)
    (h' : AuxNs165 P (aux_sym_81 o.φ O) z) (le : (aux_sym_81 o.φ O).aux_sym_61 z ≤ O.aux_sym_61 x) : ∃ (m : ℕ) (ψ : aux_sym_328 K 1 m), 0 < m ∧ m ≤ aux_sym_332 o.φ ∧
      (m = 1 → aux_sym_332 o.φ = 1) ∧ aeval ![x, 1] (map (algebraMap K (aux_sym_7932 K)) (ψ.F 0)) =
        aeval ![x, 1] (map (algebraMap K (aux_sym_7932 K)) (ψ.F 1)) * o.φ z ∧ ∀ w (c c' : K), Val P' x w c → Val P z (aux_sym_81 o.φ w) c' →
        ∃ a : K, a ≠ 0 ∧ a • ψ.aux_sym_47 ![c, 1] = ![c', 1] := by
  obtain ⟨m, α, β, m0, m1, aux_sym_1112, rel, aux_sym_6281, aux_sym_1175⟩ := (aux_sym_302 o.φ h.1 h'.1).2 le
  have fx : ∀ σ : aux_sym_7932 K ≃ₐ[K] aux_sym_7932 K, ∀ i < m, σ (α i) - α i = 0 ∧ σ (β i) - β i = 0 := fun σ => by
    obtain ⟨τ', t'⟩ := d' σ
    obtain ⟨τ, t⟩ := d σ
    have h1 := congrArg τ' rel
    simp only [Algebra.smul_def, map_add, map_sum, map_mul, map_pow, map_zero, t'.1, h.2 σ τ' t', aux_lem_290 hf o t' t,
      h'.2 σ τ t] at h1 rel
    refine aux_sym_6281 _ _ (Eq.trans ?_ (sub_eq_zero.2 (h1.trans rel.symm)))
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_sub, map_sub]; ring
  choose! a ha using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (α i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).1
  choose! b hb using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (β i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).2
  obtain ⟨G, hG⟩ : ∃ G : (ℕ → K) → AuxNs223 K 1, ∀ a, G a = ∑ i ∈ Finset.range m, C (a i) * (X 0 ^ i * X 1 ^ (m - i)) :=
    ⟨_, fun _ => rfl⟩
  have g1 : ∀ a, (G a).IsHomogeneous m := fun a => by
    rw [hG]
    refine IsHomogeneous.sum _ _ _ fun i hi => IsHomogeneous.C_mul ?_ _
    simpa only [Nat.add_sub_cancel' (Finset.mem_range.1 hi).le] using
      (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 (m - i))
  have g2 : ∀ {a : ℕ → K} {α : ℕ → aux_sym_7932 K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) → ∀ c : aux_sym_7932 K,
      aeval ![c, 1] (G a) = ∑ i ∈ Finset.range m, α i * c ^ i := fun e c => by
    rw [hG, map_sum]
    exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
  have aux_sym_8244 : (-(X 0 ^ m + G b)).IsHomogeneous m := ((isHomogeneous_X_pow 0 m).add (g1 b)).neg
  have aux_sym_10718 : ∀ c : aux_sym_7932 K, aeval ![c, 1] (-(X 0 ^ m + G b)) = -(c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i) := fun c => by
    rw [map_neg, map_add, g2 hb]; simp
  refine ⟨m, ⟨![-(X 0 ^ m + G b), G a], Fin.forall_fin_two.2 ⟨aux_sym_8244, g1 a⟩, fun y hy => ?_⟩, m0, m1, aux_sym_1112, ?_,
    fun w c c' e e' => ?_⟩
  · have aux_sym_3129 : aeval y (-(X 0 ^ m + G b)) = 0 := hy 0
    have aux_sym_2778 : aeval y (G a) = 0 := hy 1
    have y2 : y 1 = 0 := by_contra fun n => by
      have e : (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] := funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩)
      refine aux_sym_1175 ((y 1)⁻¹ * y 0) (neg_eq_zero.1 ?_) ?_
      · rw [← aux_sym_10718, ← e, aeval_eq_lem_68 aux_sym_8244, aux_sym_3129, mul_zero]
      · rw [← g2 ha, ← e, aeval_eq_lem_68 (g1 a), aux_sym_2778, mul_zero]
    rw [hG, map_neg, map_add, map_sum, Finset.sum_eq_zero fun i hi => by
      simp [y2, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)]] at aux_sym_3129
    exact funext (Fin.forall_fin_two.2 ⟨by simpa [m0.ne'] using aux_sym_3129, y2⟩)
  · have aux_sym_1654 : ∀ {a : ℕ → K} {α : ℕ → aux_sym_7932 K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) →
        aeval ![x, 1] (map (algebraMap K (aux_sym_7932 K)) (G a)) = ∑ i ∈ Finset.range m, algebraMap _ _ (α i) * x ^ i := fun e => by
      rw [hG, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
    change aeval _ (map _ (-(X 0 ^ m + G b))) = aeval _ (map _ (G a)) * _
    rw [map_neg, map_neg, map_add, map_add, aux_sym_1654 ha, aux_sym_1654 hb, neg_eq_iff_add_eq_zero, Finset.sum_mul, add_assoc,
      ← Finset.sum_add_distrib]
    exact Eq.trans (congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring)) rel
  have aux_sym_5270 : ∀ A : AuxNs223 K 1, algebraMap K (aux_sym_7932 K) (eval ![c, 1] A) = aeval ![algebraMap K (aux_sym_7932 K) c, 1] A := fun A =>
    (aeval_eq_of_mvpoly_alg_hom_lem_9 (Algebra.ofId K (aux_sym_7932 K)) _ A).trans
      (congrArg (aeval · A) (funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)))
  have aux_sym_5336 := (iff_of_alg_hom_lem_34 o.φ w _).2 e'
  rw [map_sub, o.φ.commutes] at aux_sym_5336
  have aux_sym_5555 := aux_sym_9762.alg_hom_aeval_of_mvpoly_lem_13 (v := w) (y := ![x, o.φ z]) (x := ![algebraMap K _ c, algebraMap K _ c'])
    (Fin.forall_fin_two.2 ⟨e, aux_sym_5336⟩) (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i)
  rw [show aeval ![x, o.φ z] (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i) = 0 by
    simpa [Algebra.smul_def] using rel, zero_sub, ← map_neg, w.alg_hom_iff_lem_12, neg_eq_zero] at aux_sym_5555
  have aux_sym_3657 : eval ![c, 1] (-(X 0 ^ m + G b)) = eval ![c, 1] (G a) * c' := (algebraMap K (aux_sym_7932 K)).injective (by
    rw [map_mul, aux_sym_5270, aux_sym_5270, aux_sym_10718, g2 ha, neg_eq_iff_add_eq_zero, ← aux_sym_5555, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib,
      map_add, map_sum]
    exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by simp; ring))
  have aux_sym_9236 : eval ![c, 1] (G a) ≠ 0 := fun n => aux_sym_1175 (algebraMap K _ c)
    (neg_eq_zero.1 (by rw [← aux_sym_10718, ← aux_sym_5270, aux_sym_3657, n, zero_mul, map_zero])) (by rw [← g2 ha, ← aux_sym_5270, n, map_zero])
  exact ⟨_, inv_ne_zero aux_sym_9236, funext (Fin.forall_fin_two.2
    ⟨(congrArg (_ * ·) aux_sym_3657).trans (inv_mul_cancel_left₀ aux_sym_9236 c'), inv_mul_cancel₀ aux_sym_9236⟩)⟩

end
end aux_sym_10004.C
