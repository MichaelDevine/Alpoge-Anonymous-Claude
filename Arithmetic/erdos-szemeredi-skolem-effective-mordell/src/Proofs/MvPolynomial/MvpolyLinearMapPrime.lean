module
public import Proofs.WittVector.WittMvpolySubmoduleEq8

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 AuxNs5739

namespace AuxNs6310
variable (p : ℕ) [Fact p.Prime] {s : ℕ} (m l c w₀ : ℕ)

theorem aux_lem_24712 (y : ℕ) : {b : Fin s × Fin m →₀ ℕ | finsuppDef p l y w₀ b ∧ ¬ finsuppDef p l (y - 1) w₀ b}.Finite :=
  (finsupp_le_lem_16 s m w₀).subset fun _ h => h.1.2.1

theorem aux_lem_28778 (e : (Fin s → ℤ) × Fin s) : {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (aux_sym_10461 p) b ≤ w₀ ∧
    (l + c + ∑ i, (e.1 i).natAbs) * p ^ m < Finsupp.weight (aux_sym_1715 p e.2) b}.Finite :=
  (finsupp_le_lem_16 s m w₀).subset fun _ h => h.1

def aux_sym_5493 (s : ℕ) : Finset (Σ _ : ℕ, Fin s × Fin m →₀ ℕ) :=
  (Finset.Ioc c (w₀ + l)).sigma fun y => (aux_lem_24712 p m l w₀ y).toFinset

def box (s w₀ : ℕ) : Finset (Fin s → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀

def aux_sym_10633 (s : ℕ) : Finset (Σ _ : (Fin s → ℤ) × Fin s, Fin s × Fin m →₀ ℕ) :=
  (box s w₀ ×ˢ Finset.univ).sigma fun e => (aux_lem_28778 p m l c w₀ e).toFinset

variable {m l c w₀}

theorem aux_lem_582 {e : Fin s → ℤ} {i₀ : Fin s} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (aux_sym_10461 p) b ≤ w₀)
    (h : (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (aux_sym_1715 p i₀) b) : e ∈ box s w₀ := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h₁ := (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos m)).trans_lt
    (h.trans_le ((finsupp_le_lem_9 (aux_le_lem_2944 i₀) b).trans hb))
  have h₂ := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem sum_lt_lem_3 (F : ℕ → ℕ) : ∑ x ∈ aux_sym_5493 p m l c w₀ s, F x.1 =
    ∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | finsuppDef p l y w₀ b ∧ ¬ finsuppDef p l (y - 1) w₀ b}.ncard * F y := by
  rw [finsum_cond_eq_sum_of_cond_iff (t := Finset.Ioc c (w₀ + l)), aux_sym_5493, Finset.sum_sigma]
  · exact Finset.sum_congr rfl fun y _ => by
      rw [Set.ncard_eq_toFinset_card _ (aux_lem_24712 p m l w₀ y), ← smul_eq_mul, ← Finset.sum_const]
  · intro y hy
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hy)
    refine ⟨fun h => Finset.mem_Ioc.2 ⟨h, ?_⟩, fun h => (Finset.mem_Ioc.1 h).1⟩
    by_contra hle
    exact hb' (aux_lem_10278 p l (by omega) (of_finsupp_lem_4 p l hb.2.1))

theorem finsupp_sum_le_lem_3 (F : ℕ) : ∑ _x ∈ aux_sym_10633 p m l c w₀ s, F =
    ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (aux_sym_10461 p) b ≤ w₀ ∧
      (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (aux_sym_1715 p i₀) b}.ncard * F := by
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := box s w₀), aux_sym_10633, Finset.sum_sigma, Finset.sum_product]
  · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by
      rw [Set.ncard_eq_toFinset_card _ (aux_lem_28778 p m l c w₀ (e, i)), Finset.sum_const, smul_eq_mul]
  · intro e he
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hi)
    exact aux_lem_582 p hb hb'

end AuxNs6310
open AuxNs6310

theorem prime_lem_9 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], auxDef_6085 p K := by
  classical
  intro p _ K _ _ h_step_3954 h_step_42314 hLog h_step_10487 h_step_22293 h_step_30335 h_step_40647 s g H l c' B R _ _ _ Φ 𝒯 hs hg hH hp hc m c
  have hB : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨𝒯.root⟩
  obtain ⟨w₀, hw⟩ := h_step_22293 s g (Fintype.card B * H) l c' hs hg (Nat.mul_pos hB hH) hp (by rwa [← mul_assoc])
  have c0 : 0 < c := by
    refine Nat.mul_pos four_pos (Nat.pos_of_ne_zero fun h => ?_)
    rw [h, pow_zero, Nat.lt_one_iff] at hc
    exact absurd hc (by positivity)
  have aux_sym_8380 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  choose h_step_565 h_step_7159 h_step_31635 using fun β h => h_step_3954 s g H m R Φ _ _ (𝒯.E β h) hg
  obtain ⟨η, hη⟩ : ∃ η : B → Fin m → aux_sym_7179 R s m, ∀ β h, η β = h_step_565 β h :=
    ⟨fun β => if h : β = 𝒯.root then 0 else h_step_565 β h, fun β h => dif_neg h⟩
  have h_step_48100 : {b : Fin s × Fin m →₀ ℕ | finsuppDef p l c w₀ b}.Finite := (finsupp_le_lem_16 s m w₀).subset fun _ h => h.2.1
  choose L hL using fun β => linear_map_eq_lem_32 𝒯 η (l * p ^ m) (𝒯.rk β) β
  obtain ⟨E, hE⟩ : ∃ E : B → (h_step_48100.toFinset × (Fin s → Fin (p ^ m + 1)) → K) →ₗ[K] aux_sym_7179 R s m, ∀ β u, E β u =
      auxDef_11088 p K 𝒯 η (l * p ^ m) (prodDef_77 K h_step_48100.toFinset (p ^ m) (𝒯.ξ 𝒯.root) u) (𝒯.rk β) β :=
    ⟨fun β => (L β).restrictScalars K ∘ₗ prodDef_77 K h_step_48100.toFinset (p ^ m) (𝒯.ξ 𝒯.root), fun β u => (hL β _).symm⟩
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : B → (Fin s → ℤ) × Fin s → aux_sym_7179 R s m →ₗ[R] aux_sym_7179 R s m, ∀ β e Q,
      Z β e Q = wittAlgHomCoeffDef_2 p R m e.1 e.2 (aevalProdDef p (𝒯.ξ β) (𝒯.aux_sym_444 β) (l * p ^ m) Q) :=
    ⟨fun β e => (wittAlgHomCoeffDef_2 p R m e.1 e.2).toLinearMap ∘ₗ LinearMap.mulLeft R (C ((∏ i, 𝒯.aux_sym_444 β i) ^ (l * p ^ m))) ∘ₗ
      (aeval fun v : Fin s × Fin m => (C (𝒯.ξ β v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v : aux_sym_7179 R s m)).toLinearMap, fun _ _ _ => rfl⟩
  let aux_sym_8606 := fun u β => (∀ b ∈ (E β u).support, finsuppDef p l c w₀ b) ∧
    ∀ b, (E β u).coeff b ∈ Φ.F (s * p ^ m + 𝒯.rk β * (25 * g * s * c * p ^ m))
  have pre : ∀ u β, (∀ β', 𝒯.rk β' < 𝒯.rk β → aux_sym_8606 u β') → AuxNs5760 (aux_sym_10461 p) w₀ (E β u) ∧
      (∀ y ≥ c, ∀ b, finsuppDef p l y w₀ b → (E β u).coeff b ∈ Φ.F (s * p ^ m + 25 * g * s ^ 2 * y * p ^ m)) ∧
      ∀ b, finsuppDef p l c w₀ b → (E β u).coeff b ∈ Φ.F (s * p ^ m + 𝒯.rk β * (25 * g * s * c * p ^ m)) := by
    intro u β ih
    by_cases h : β = 𝒯.root
    · have co := coeff_eq_zero_of_finset_lem_3 K Φ h_step_48100.toFinset (p ^ m) (fun i => (𝒯.inv 𝒯.root i).2.1) u
      rw [h, hE, aux_eq_lem_14191]
      exact ⟨fun b hb => (h_step_48100.mem_toFinset.1 (not_not.1 fun hA => mem_support_iff.1 hb ((co b).2 hA))).2.1,
        fun y _ b _ => Φ.mono (Nat.le_add_right _ _) (co b).1, fun b _ => Φ.mono (Nat.le_add_right _ _) (co b).1⟩
    · obtain ⟨lt, hi, -⟩ := 𝒯.step β h
      obtain ⟨e1, e2⟩ := h_step_42314 s H m g l c w₀ _ R Φ (𝒯.pos β) _ _ (η β) _ (aux_eq_lem_6484 Φ (𝒯.E β h))
        (aux_mem_lem_2201 Φ _ hg) (aux_mem_lem_1951 Φ _ hg) (by simpa only [hη β h, hi] using h_step_7159 β h) (ih _ lt).1 (ih _ lt).2
      rw [hE, aux_lem_7272 𝒯 η _ _ h, ← hE]
      refine ⟨e1, fun y hy b hb => Φ.mono (aux_le_lem_9562 (lt.trans_le (𝒯.aux_sym_8621 β)) hy) (e2 y hy b hb),
        fun b hb => Φ.mono ?_ (e2 c le_rfl b hb)⟩
      rw [add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  have good : ∀ u r β, 𝒯.rk β < r → (∀ β', 𝒯.rk β' < r → ∀ x ∈ aux_sym_5493 p m l c w₀ s, (E β' u).coeff x.2 = 0) → aux_sym_8606 u β := by
    intro u r
    induction r with
    | zero => exact fun β h => absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro β hβ aux_sym_6589
      obtain ⟨p1, -, aux_sym_838⟩ := pre u β fun β' h => ih β' (by omega) fun β'' h' => aux_sym_6589 β'' (by omega)
      have sh : ∀ b ∈ (E β u).support, finsuppDef p l c w₀ b := fun b hb => by
        by_contra hn
        obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := aux_lem_27692 p l (p1 b hb) hn
        exact mem_support_iff.1 hb (aux_sym_6589 β hβ ⟨y, b⟩
          (Finset.mem_sigma.2 ⟨Finset.mem_Ioc.2 ⟨aux_sym_2778, y2⟩, (Set.Finite.mem_toFinset _).2 h_step_28263⟩))
      refine ⟨sh, fun b => ?_⟩
      by_cases hb : b ∈ (E β u).support
      · exact aux_sym_838 b (sh b hb)
      · rw [notMem_support_iff.1 hb]
        exact zero_mem _
  have twist := fun u β (h : aux_sym_8606 u β) => hLog s H m l c w₀ _ R Φ (𝒯.ξ β) (𝒯.aux_sym_444 β) _ (𝒯.inv β) h.1 h.2
  have small : ∀ u β, aux_sym_8606 u β → ∀ b, (aevalProdDef p (𝒯.ξ β) (𝒯.aux_sym_444 β) (l * p ^ m) (E β u)).coeff b ∈
      Φ.F (27 * g * s ^ 2 * c * p ^ m) := fun u β h b =>
    Φ.mono (aux_le_lem_1091 (𝒯.aux_sym_8621 β) hs hg c0) ((twist u β h).2.1 b)
  obtain ⟨u, u0, hu⟩ := h_step_30335 _ R (B × (aux_sym_5493 p m l c w₀ s ⊕ aux_sym_10633 p m l c w₀ s))
    (fun n => n.2.elim (fun _ => 𝒯.rk n.1) fun _ => s + 1)
    (fun n => n.2.elim (fun x => (lcoeff R x.1.2).restrictScalars K ∘ₗ E n.1)
      fun x => (lcoeff R x.1.2 ∘ₗ Z n.1 x.1.1).restrictScalars K ∘ₗ E n.1)
    (fun n => Φ.F (n.2.elim (fun x => s * p ^ m + 25 * g * s ^ 2 * x.1.1 * p ^ m) fun _ => 27 * g * s ^ 2 * c * p ^ m))
    (fun n => (Φ.fin _).1)
    (by
      rintro ⟨β, x | x⟩ u aux_sym_6589
      · obtain ⟨x1, aux_sym_9368⟩ := Finset.mem_sigma.1 x.2
        exact (pre u β fun β' h => good u _ β' h fun β'' h' x hx => aux_sym_6589 (β'', .inl ⟨x, hx⟩) h').2.1 _
          (Finset.mem_Ioc.1 x1).1.le _ ((Set.Finite.mem_toFinset _).1 aux_sym_9368).1
      · have := (h_step_10487 s m R x.1.1.1 x.1.1.2 _).2.1 _ (small u β (good u (s + 1) β (Nat.lt_succ_of_le (𝒯.aux_sym_8621 β))
          fun β'' h' x hx => aux_sym_6589 (β'', .inl ⟨x, hx⟩) h')) x.1.2
        rwa [← aux_sym_5944] at this)
    (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ h_step_48100]
      refine lt_of_le_of_lt ?_ hw
      rw [← sum_lt_lem_3 p fun y => (52 * g * s ^ 2 * y * p ^ m) ^ s, ← finsupp_sum_le_lem_3 p, Fintype.sum_prod_type,
        mul_assoc (Fintype.card B)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => ?_).trans_eq (smul_eq_mul _ _)
      rw [Fintype.sum_sum_type, mul_add H, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort (aux_sym_5493 p _ l _ w₀ s),
        ← Finset.sum_coe_sort (aux_sym_10633 p _ l _ w₀ s)]
      refine Nat.add_le_add (Finset.sum_le_sum fun x _ => (Φ.fin _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
        (Finset.sum_le_sum fun x _ => (Φ.fin _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      · exact aux_le_lem_9158 hs hg aux_sym_8380 (c0.trans (Finset.mem_Ioc.1 (Finset.mem_sigma.1 x.2).1).1)
      · have : 0 < g * s ^ 2 * c * p ^ m := by positivity
        change 27 * g * s ^ 2 * c * p ^ m + 1 ≤ 52 * g * s ^ 2 * c * p ^ m
        linarith)
  have all : ∀ β, aux_sym_8606 u β := fun β =>
    good u (s + 1) β (Nat.lt_succ_of_le (𝒯.aux_sym_8621 β)) fun β' _ x hx => hu (β', .inl ⟨x, hx⟩)
  obtain ⟨⟨a, -⟩, -⟩ := Function.ne_iff.1 u0
  have hw₀ := aux_le_lem_2854 p l (h_step_48100.mem_toFinset.1 a.2)
  refine ⟨linearMapFinsetDef_2 K _ _ u, fun β => aevalProdDef p (𝒯.ξ β) (𝒯.aux_sym_444 β) (l * p ^ m) (E β u), ne_zero_of_finset_lem_6 K _ _ u0,
    mem_of_prime_finset_lem_3 K p (fun b hb i => ?_) u,
    fun β => ⟨small u β (all β), fun b hb => ((twist u β (all β)).1 b hb).trans hw₀, fun e i₀ b hb => ?_⟩, fun A _ _ z β => ?_⟩
  · have h := (abs_le.1 ((h_step_48100.mem_toFinset.1 hb).1 i)).2
    have : ((Finsupp.weight (aux_sym_1715 p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  · by_contra hlt
    have h₁ := (h_step_10487 s m R e i₀ _).1 _ (twist u β (all β)).1 b hb
    have h₂ := hu (β, .inr ⟨⟨(e, i₀), b⟩, Finset.mem_sigma.2 ⟨Finset.mem_product.2
      ⟨aux_lem_582 p h₁ (not_le.1 hlt), Finset.mem_univ _⟩, (Set.Finite.mem_toFinset _).2 ⟨h₁, not_le.1 hlt⟩⟩⟩)
    exact mem_support_iff.1 hb ((congrArg (·.coeff b) (aux_sym_5944 β (e, i₀) (E β u))).symm.trans h₂)
  · rw [coeff_eval_of_witt_lem K p _ _ (𝒯.ξ 𝒯.root) z.f _ (z.aux_sym_5807 𝒯.root),
      h_step_40647 s g H m (l * p ^ m) B R Φ 𝒯 η (fun β h => by rw [hη β h]; exact h_step_31635 β h) _ A z β, ← hE,
      (twist u β (all β)).2.2 A z.f.toRingHom, map_mul, mul_pow, mul_assoc]
    rfl

end aux_sym_5167.aux_sym_10678.AuxNs27
