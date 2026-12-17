import Proofs.Scheme.SchemeNumberFieldMatrix4

set_option autoImplicit false
noncomputable section
open AuxNs4536 CategoryTheory MonObj Matrix Multiplicative MulAction

namespace aux_sym_9716.P.AuxNs3831

section
variable {aux_sym_4746 β : Type} [Group aux_sym_4746] [Fintype β] [DecidableEq β]

def ev (n : ℕ+) : aux_sym_9716.aux_sym_6885 →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp aux_sym_9716.aux_sym_6885.subtype

theorem aux_lem_6856 {κ : Type} (n : ℕ+) (u : Matrix κ β aux_sym_9716.aux_sym_6885) : aux_sym_9716.aux_sym_3555 n u = u.map (ev n) := rfl

def aux_sym_192 (L : aux_sym_9716.aux_sym_10109 aux_sym_4746 β) (n : ℕ+) : MulAction aux_sym_4746 (β → ZMod n) where
  smul s p := aux_sym_9716.aux_sym_3555 n (L.ρ s) *ᵥ p
  one_smul p := by
    change aux_sym_9716.aux_sym_3555 n (L.ρ 1) *ᵥ p = p
    rw [map_one, aux_lem_6856, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  mul_smul s t p := by
    change aux_sym_9716.aux_sym_3555 n (L.ρ (s * t)) *ᵥ p = aux_sym_9716.aux_sym_3555 n (L.ρ s) *ᵥ (aux_sym_9716.aux_sym_3555 n (L.ρ t) *ᵥ p)
    rw [map_mul, aux_lem_6856, aux_lem_6856, aux_lem_6856, Matrix.map_mul, mulVec_mulVec]

def pm (L : aux_sym_9716.aux_sym_10109 aux_sym_4746 β) (n : ℕ+) : aux_sym_4746 →* Equiv.Perm (β → ZMod n) :=
  letI := aux_sym_192 L n
  { toFun := MulAction.toPerm
    map_one' := Equiv.ext (one_smul aux_sym_4746)
    map_mul' := fun s t => Equiv.ext (mul_smul s t) }

theorem eq_of_zmod_lem_70 (L : aux_sym_9716.aux_sym_10109 aux_sym_4746 β) (n : ℕ+) (s : aux_sym_4746) (p : β → ZMod n) :
    pm L n s p = aux_sym_9716.aux_sym_3555 n (L.ρ s) *ᵥ p := rfl
end

theorem aux_le_lem_3610 {β : Type} [Fintype β] [DecidableEq β] (n : ℕ+) [Fact (n : ℕ).Prime]
    (hβ : Fintype.card β ≠ 0) (S : Subgroup (Equiv.Perm (β → ZMod n))) (hS : IsPGroup (n : ℕ) S)
    (h0 : ∀ x ∈ S, x 0 = 0) : ((n : ℕ) : ℕ∞) ≤ (fixedPoints S (β → ZMod n)).encard := by
  have h_step_37899 : (n : ℕ) ∣ Nat.card (β → ZMod n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    exact dvd_pow_self _ hβ
  have h1 : Nat.card (β → ZMod n) % n = Nat.card (fixedPoints S (β → ZMod n)) % n :=
    hS.card_modEq_card_fixedPoints _
  have h_step_23571 : (n : ℕ) ∣ Nat.card (fixedPoints S (β → ZMod n)) :=
    Nat.dvd_of_mod_eq_zero (by rw [← h1]; exact Nat.mod_eq_zero_of_dvd h_step_37899)
  have aux_sym_8036 : (fixedPoints S (β → ZMod n)).Nonempty := ⟨0, fun x => h0 x.1 x.2⟩
  have hfin : (fixedPoints S (β → ZMod n)).Finite := Set.toFinite _
  haveI := aux_sym_8036.to_subtype
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq]
  exact_mod_cast Nat.le_of_dvd Nat.card_pos h_step_23571

theorem aux_sym_35 {K : aux_decl_563} {A : AuxNs6036 K} {g : ℕ} (Φ : aux_sym_9716.aux_sym_2504 A g) (n : ℕ+) (s : aux_sym_9716.AuxNs181 K)
    (h : ∀ P : aux_sym_9716.AuxStruct92 A, P ^ (n : ℕ) = 1 → aux_sym_9716.aux_sym_47 s P = P) (p : aux_sym_9078.aux_sym_6975 g → ZMod n) :
    pm Φ.L n s p = p := by
  have e := Φ.law s n p
  rw [h (Φ.t n (ofAdd p)) (((Φ.aux_sym_6437 n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩))] at e
  rw [eq_of_zmod_lem_70]
  exact (ofAdd.injective ((Φ.aux_sym_6437 n).1 e)).symm

theorem aux_sym_110 {K : aux_decl_563} {A : AuxNs6036 K} {g : ℕ} (Φ : aux_sym_9716.aux_sym_2504 A g) (hg : g ≠ 0) (n : ℕ+)
    (hn : (n : ℕ).Prime) (H : Subgroup (aux_sym_9716.AuxNs181 K))
    (hs : ∀ s ∈ H, ∃ k : ℕ, ∀ P : aux_sym_9716.AuxStruct92 A, P ^ (n : ℕ) = 1 → aux_sym_9716.aux_sym_47 (s ^ (n : ℕ) ^ k) P = P) :
    ((n : ℕ) : ℕ∞) ≤ {P : aux_sym_9716.AuxStruct92 A | IsOfFinOrder P ∧ ∀ s ∈ H, aux_sym_9716.aux_sym_47 s P = P}.encard := by
  haveI := Fact.mk hn
  have hG : IsPGroup (n : ℕ) (H.map (pm Φ.L n)) := by
    rintro ⟨x, hx⟩
    obtain ⟨s, h_step_53213, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨k, hk⟩ := hs s h_step_53213
    refine ⟨k, Subtype.ext ?_⟩
    have e : pm Φ.L n (s ^ (n : ℕ) ^ k) = 1 := Equiv.ext (aux_sym_35 Φ n _ hk)
    rw [map_pow] at e
    simpa using e
  have hc : Fintype.card (aux_sym_9078.aux_sym_6975 g) ≠ 0 := by
    simp only [aux_sym_9078.aux_sym_6975, Fintype.card_sum, Fintype.card_fin]; omega
  have hinj : Set.InjOn (fun p : aux_sym_9078.aux_sym_6975 g → ZMod n => Φ.t n (ofAdd p))
      (fixedPoints (H.map (pm Φ.L n)) (aux_sym_9078.aux_sym_6975 g → ZMod n)) :=
    fun p _ q _ h => ofAdd.injective ((Φ.aux_sym_6437 n).1 h)
  refine (aux_le_lem_3610 n hc _ hG ?_).trans (hinj.encard_image.symm.le.trans (Set.encard_mono ?_))
  · intro x hx
    obtain ⟨s, -, rfl⟩ := Subgroup.mem_map.1 hx
    rw [eq_of_zmod_lem_70, mulVec_zero]
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨(n : ℕ), n.pos,
      ((Φ.aux_sym_6437 n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)⟩, fun s h_step_53213 => ?_⟩
    have e : pm Φ.L n s p = p := hp ⟨pm Φ.L n s, Subgroup.mem_map_of_mem _ h_step_53213⟩
    rw [eq_of_zmod_lem_70] at e
    show aux_sym_9716.aux_sym_47 s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)
    rw [Φ.law, e]

end aux_sym_9716.P.AuxNs3831

open AuxNs4536 in
theorem aux_sym_9716.P.aux_sym_8107 (hW : aux_sym_9716.aux_sym_8238) : aux_sym_9716.AuxNs3831 := by
  intro K _ A _ Φ X hT hd l hl hs
  have h := aux_sym_9716.P.AuxNs3831.aux_sym_110 Φ hd ⟨l, hl.pos⟩ hl (fixingSubgroup (aux_sym_9716.AuxNs181 K) {ζ : aux_sym_335 | IsOfFinOrder ζ})
    (fun s h_step_53213 => hs s fun ζ hζ => (mem_fixingSubgroup_iff _).1 h_step_53213 ζ hζ)
  have h' : (l : ℕ∞) ≤ _ := h
  have hsub : {P : aux_sym_9716.AuxStruct92 A | IsOfFinOrder P ∧
        ∀ s ∈ fixingSubgroup (aux_sym_9716.AuxNs181 K) {ζ : aux_sym_335 | IsOfFinOrder ζ}, aux_sym_9716.aux_sym_47 s P = P} ⊆
      {P : aux_sym_9716.AuxStruct92 A | IsOfFinOrder P ∧
        ∀ s : aux_sym_335 ≃ₐ[K] aux_sym_335, (∀ x, aux_sym_9716.complexDef_637 x → s x = x) → aux_sym_9716.aux_sym_47 s P = P} :=
    fun P hP => ⟨hP.1, fun s hs' => hP.2 s ((mem_fixingSubgroup_iff _).2 fun ζ hζ => hs' ζ (hW.1 ζ hζ))⟩
  exact_mod_cast h'.trans ((Set.encard_mono hsub).trans hT.1)
