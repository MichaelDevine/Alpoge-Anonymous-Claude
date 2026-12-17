import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq21
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq22
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff4
import Proofs.Galois.GaloisNumberFieldPlaceEq41

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem of_galois_number_field_lem_23 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)}
    (hpos : 0 < idealCardDef_2 K L m) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥ ∧ IsCoprime q m) {k : ℕ}
    (hk : idealCardDef_2 K L m ∣ k) : idealAlgHomDef K L m (q ^ k) ⊤ := by
  have hfin : Finite (aux_sym_28.aux_sym_5508 K L m) :=
    Nat.finite_of_card_ne_zero (by rw [aux_sym_28.card_eq_lem_129]; omega)
  have := aux_sym_28.aux_lem_20153 K L m
  let s : aux_sym_28.idealSubmonoidDef K m := ⟨q, hq⟩
  have hfo : ∀ y : aux_sym_28.aux_sym_5508 K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => y ^ n)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ i)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq.symm
    · refine ⟨i - j, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ j)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq
  have h_step_45540 : Nat.card (aux_sym_28.aux_sym_5508 K L m)ˣ = idealCardDef_2 K L m := by
    rw [← aux_sym_28.card_eq_lem_129 K L m]
    exact Nat.card_congr (Equiv.ofBijective (fun u => (u : aux_sym_28.aux_sym_5508 K L m))
      ⟨fun u v h => Units.ext h, fun y => ⟨(hfo y).unit, rfl⟩⟩)
  have hx1 : ((aux_sym_28.auxDef_5677 K L m).mk' s) ^ k = 1 := by
    obtain ⟨c, rfl⟩ := hk
    have hu : (hfo ((aux_sym_28.auxDef_5677 K L m).mk' s)).unit ^ idealCardDef_2 K L m = 1 := by
      rw [← h_step_45540]
      exact pow_card_eq_one'
    have h2 : ((aux_sym_28.auxDef_5677 K L m).mk' s) ^ idealCardDef_2 K L m = 1 := by
      have := congrArg Units.val hu
      rw [Units.val_pow_eq_pow_val, Units.val_one] at this
      exact this
    rw [pow_mul, h2, one_pow]
  have h3 : (aux_sym_28.auxDef_5677 K L m).mk' (s ^ k) = (aux_sym_28.auxDef_5677 K L m).mk' 1 := by
    rw [map_pow, map_one]
    exact hx1
  have h4 : idealAlgHomDef K L m (s ^ k).1 (1 : aux_sym_28.idealSubmonoidDef K m).1 :=
    (Con.eq (aux_sym_28.auxDef_5677 K L m)).mp h3
  rwa [SubmonoidClass.coe_pow, OneMemClass.coe_one, Ideal.one_eq_top] at h4

theorem ideal_iff_of_galois_number_field_lem (hH : numberFieldComplexDerivDef_4) (h₁ : galoisNumberFieldFinrankDef_13)
    (h₂ : galoisNumberFieldFinrankDef_19) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ idealDef_114 K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
        (idealComplexProdDef_2 K L ψ I = 1 ↔ idealAlgHomDef K L m I ⊤) := by
  classical
  have hc : IsCyclic Gal(L/K) := of_complex_lem_147 ψ hψ
  obtain ⟨m₀, hm₀, hsupp, hle⟩ := h₁ K L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm h_step_9665
  have hidx : idealCardDef_2 K L m = Module.finrank K L :=
    le_antisymm (h₂ K L m hm) (hle m hm h_step_9665)
  have h_step_51797 : ∀ p : Ideal (𝓞 K), p.IsMaximal → idealDef_114 K L p → m ≤ p :=
    fun p hp hr => h_step_9665.trans ((hsupp p hp).2 hr)
  have hsurj := ideal_subgroup_eq_of_galois_lem h₁ hc m hm
  refine ideal_iff_of_finrank_subgroup_lem ψ hψ hm h_step_51797 hidx hsurj ?_
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  have hcard : Nat.card Gal(L/K) = Module.finrank K L :=
    IsGalois.card_aut_eq_finrank (F := K) (E := L)
  have h_step_41157 : orderOf g = Module.finrank K L := by
    rw [← hcard]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨q₀, hq₀, h_step_956, -, u, hu, hfq⟩ := ideal_coprime_eq_of_galois_lem hab g hm
  have hgen : orderOf (aux_decl_111 K L q₀) = Module.finrank K L := by
    rw [hfq, hu.symm.orderOf_pow, h_step_41157]
  have aux_sym_8036 : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)
  have htop : ∀ x : Gal(L/K), ∃ a : ℕ, aux_decl_111 K L q₀ ^ a = x := by
    have hz : Subgroup.zpowers (aux_decl_111 K L q₀) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hgen, hcard])
    intro x
    have hx : x ∈ Subgroup.zpowers (aux_decl_111 K L q₀) := by
      rw [hz]
      exact Subgroup.mem_top x
    obtain ⟨a, ha⟩ := mem_powers_iff_mem_zpowers.mpr hx
    exact ⟨a, ha⟩
  have aux_sym_5024 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      ∃ k : ℕ, idealAlgHomDef K L m I (q₀ ^ k) ∧
        idealComplexProdDef_2 K L ψ I = ((ψ (aux_decl_111 K L q₀) : ℂˣ) : ℂ) ^ k := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exact (h Ideal.zero_eq_bot).elim
    · intro x hx _ _
      rw [Ideal.isUnit_iff] at hx
      subst hx
      refine ⟨0, ?_, ?_⟩
      · rw [pow_zero, Ideal.one_eq_top]
        exact aux_sym_28.of_ideal_lem_117 _
      · rw [eq_of_complex_lem_1106, pow_zero]
    · intro a p ha hp ih _ hcop
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have ha0 : a ≠ ⊥ := ha
      obtain ⟨aux_sym_6094, ham⟩ := IsCoprime.mul_left_iff.mp hcop
      obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := ih ha0 ham
      have h_step_15199 : p.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp0
      obtain ⟨b, hb⟩ := htop (aux_decl_111 K L p)
      refine ⟨b + k, ?_, ?_⟩
      · rw [pow_add]
        exact aux_sym_28.of_ideal_lem_5 (of_galois_number_field_lem_13 hH h₁ h₂ ψ hψ m hm h_step_51797 hidx
          h_step_15199 hq₀ aux_sym_6094 h_step_956 hgen b hb.symm) aux_sym_6640
      · rw [eq_of_ideal_complex_lem_7 ψ hp0 ha0, eq_of_ideal_complex_lem_6 ψ h_step_15199 hp0, aux_sym_969, ← hb, map_pow,
          Units.val_pow_eq_pow_val, pow_add]
  intro I hI hIm h1
  obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := aux_sym_5024 I hI hIm
  have hdvd : Module.finrank K L ∣ k := by
    rw [← hgen, ← orderOf_injective ψ hψ (aux_decl_111 K L q₀)]
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← aux_sym_969, h1, Units.val_one]
  have hpos : 0 < idealCardDef_2 K L m := by
    rw [hidx]
    exact Module.finrank_pos
  exact aux_sym_28.of_ideal_lem_20 aux_sym_6640 (of_galois_number_field_lem_23 hpos ⟨aux_sym_8036 q₀ hq₀, h_step_956⟩ (hidx ▸ hdvd))

end

end AuxNs3766

end AuxNs288
