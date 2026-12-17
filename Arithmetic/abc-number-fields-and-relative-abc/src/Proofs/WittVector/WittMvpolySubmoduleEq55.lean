import Proofs.WittVector.WittNumberFieldPlace23
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomLe5
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem12
import Proofs.WittVector.WittMvpolySubmodule105
import Proofs.WittVector.WittMvpolySubmodule118
import Proofs.WittVector.WittMvpolySubmodule103
import Proofs.WittVector.WittMvpolyPolyLe7

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

namespace AuxNs6482

variable {p : ℕ} {K : Type} [Field K]

theorem aux_lem_7174 [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) :
    ev K dep (aux_sym_3628.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [aux_sym_3628.map, WittVector.map_coeff]

theorem aux_eq_lem_8218 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : aux_sym_3628 p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem witt_eq_of_mvpoly_prime_lem [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : aux_sym_3628 p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (wittMvpolyRingHomDef p K z P) = WittVector.truncate n (wittMvpolyRingHomDef p K z' P) := by
  unfold wittMvpolyRingHomDef
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem witt_of_mvpoly_alg_hom_lem [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : aux_sym_3628 p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (wittMvpolyRingHomDef p K z P) = wittMvpolyRingHomDef p K (aux_sym_3628.map f.toRingHom z) P := by
  unfold wittMvpolyRingHomDef
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem aux_lem_23598 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : aux_sym_3628 p ι S) (v : aux_sym_384 dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem witt_lem_63 [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : aux_sym_3628 p ι S) (l : ι) :
    WittVector.truncate n
        (aux_sym_3628.map (ev K (fun _ : ι => n) z).toRingHom (aux_sym_3790 p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, aux_sym_3628.map, WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk, j.2,
    dite_true]
  exact aux_lem_23598 _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def coeffDef_33 : AuxNs536 K n α := (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : α => n) K) den).coeff 0

abbrev localizationDef_3 : Type := Localization.Away (coeffDef_33 p K n den)

def aux_sym_10398 : aux_sym_3628 p α (localizationDef_3 p K n den) :=
  aux_sym_3628.map (IsScalarTower.toAlgHom K (AuxNs536 K n α) (localizationDef_3 p K n den)).toRingHom
    (aux_sym_3790 p (fun _ : α => n) K)

theorem alg_hom_coeff_lem_3 :
    (wittMvpolyRingHomDef p K (aux_sym_10398 p K n den) den).coeff 0 =
      algebraMap _ (localizationDef_3 p K n den) (coeffDef_33 p K n den) := by
  rw [aux_sym_10398, ← witt_of_mvpoly_alg_hom_lem, WittVector.map_coeff]
  rfl

def wittLocalizationDef [CharP (localizationDef_3 p K n den) p] : (WittVector p (localizationDef_3 p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (coeffDef_33 p K n den)).unit)
    (A := wittMvpolyRingHomDef p K (aux_sym_10398 p K n den) den) (by
      rw [alg_hom_coeff_lem_3, IsUnit.unit_spec])

def auxDef_11781 [CharP (localizationDef_3 p K n den) p] : aux_sym_3628 p (α ⊕ β) (localizationDef_3 p K n den) :=
  Sum.elim (aux_sym_10398 p K n den) fun l =>
    ↑(wittLocalizationDef p K n den)⁻¹ * wittMvpolyRingHomDef p K (aux_sym_10398 p K n den) (num l)

theorem coeff_eq_lem_188 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : aux_sym_3628 p α S) :
    ev K (fun _ : α => n) x (coeffDef_33 p K n den) = (wittMvpolyRingHomDef p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (witt_eq_of_mvpoly_prime_lem n _ x (witt_lem_63 (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← witt_of_mvpoly_alg_hom_lem, WittVector.map_coeff]
  rfl

def localizationAlgHomSubmonoidDef_2 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : aux_sym_3628 p α S)
    (h : IsUnit ((wittMvpolyRingHomDef p K x den).coeff 0)) : localizationDef_3 p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (coeffDef_33 p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, coeff_eq_lem_188 p K n den hn]
    exact h.pow k)

theorem alg_hom_eq_of_coeff_lem_2 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : aux_sym_3628 p α S)
    (h : IsUnit ((wittMvpolyRingHomDef p K x den).coeff 0)) (r : AuxNs536 K n α) :
    localizationAlgHomSubmonoidDef_2 p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [localizationAlgHomSubmonoidDef_2, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem eq_of_coeff_lem_9 [CharP (localizationDef_3 p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : aux_sym_3628 p (α ⊕ β) S) (h : IsUnit ((wittMvpolyRingHomDef p K (x ∘ .inl) den).coeff 0))
    (h_step_17762 : ∀ l, wittMvpolyRingHomDef p K (x ∘ .inl) den * x (.inr l) = wittMvpolyRingHomDef p K (x ∘ .inl) (num l))
    (A : AuxNs536 K n (α ⊕ β)) :
    ev K _ x A = localizationAlgHomSubmonoidDef_2 p K n den hn (x ∘ .inl) h (ev K _ (auxDef_11781 p K n den num) A) := by
  set ψ := localizationAlgHomSubmonoidDef_2 p K n den hn (x ∘ .inl) h
  have h_step_31574 : ∀ a, WittVector.truncate n (aux_sym_3628.map ψ.toRingHom (aux_sym_10398 p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : aux_sym_3628.map ψ.toRingHom (aux_sym_10398 p K n den) a =
        aux_sym_3628.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (aux_sym_3790 p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [aux_sym_3628.map, aux_sym_10398, WittVector.map_coeff]
      exact alg_hom_eq_of_coeff_lem_2 p K n den hn _ h _
    rw [e, witt_lem_63]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (wittMvpolyRingHomDef p K (aux_sym_10398 p K n den) P)) =
      WittVector.truncate n (wittMvpolyRingHomDef p K (x ∘ .inl) P) := fun P => by
    rw [witt_of_mvpoly_alg_hom_lem]
    exact witt_eq_of_mvpoly_prime_lem n _ _ h_step_31574 P
  have key : ∀ l, WittVector.truncate n (aux_sym_3628.map ψ.toRingHom (auxDef_11781 p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact h_step_31574 a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(wittLocalizationDef p K n den)⁻¹) *
          WittVector.truncate n (wittMvpolyRingHomDef p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(wittLocalizationDef p K n den) : WittVector p (localizationDef_3 p K n den)) =
            wittMvpolyRingHomDef p K (aux_sym_10398 p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : aux_sym_3628.map ψ.toRingHom (auxDef_11781 p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(wittLocalizationDef p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (wittMvpolyRingHomDef p K (aux_sym_10398 p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← h_step_17762 l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← aux_lem_7174, aux_eq_lem_8218 n x (aux_sym_3628.map ψ.toRingHom (auxDef_11781 p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem aux_lem_28885 : AuxNs4162 := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 h_step_17762 hA
  have hu : IsUnit ((wittMvpolyRingHomDef p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (localizationDef_3 p K n den) :=
    (localizationAlgHomSubmonoidDef_2 p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (localizationDef_3 p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have aux_sym_6647 : ev K _ (auxDef_11781 p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (coeffDef_33 p K n den))
      (ev K _ (auxDef_11781 p K n den num) A)
    have h1 := congrArg (localizationAlgHomSubmonoidDef_2 p K n den hn _ hu) hrm
    rw [map_mul, ← eq_of_coeff_lem_9 p K n den num hn x hu h_step_17762 A, hA, zero_mul, alg_hom_eq_of_coeff_lem_2] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' h_step_51736 h_step_34879
  rw [eq_of_coeff_lem_9 p K n den num hn x' (isUnit_iff_ne_zero.mpr h_step_51736) h_step_34879 A, aux_sym_6647, map_zero]

end AuxNs6482

open AuxNs6482 in
theorem aux_lem_33290 : AuxNs6482 := fun _ => aux_lem_28885

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem coeff_of_witt_mvpoly_lem_7 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : aux_sym_3628 p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (aux_sym_5221 p K n (β := β) den) =
      (wittMvpolyRingHomDef p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [aux_sym_5221, map_pow]
  congr 1
  have key : ∀ W : WittVector p (AuxNs536 K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (AuxNs536 K n (α ⊕ β)))) (fun a => aux_sym_3790 p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, aux_sym_3790, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _

theorem aux_lem_29966 : AuxNs793 := by
  intro aux_sym_6476 aux_sym_10562 aux_sym_7162 N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ h_step_27413 x hx h_step_12634
  by_cases h0 : aux_sym_5221 p (aux_sym_7932 p) n (β := β) den = 0
  · have h := congrArg (ev (aux_sym_7932 p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [coeff_of_witt_mvpoly_lem_7 hn, map_zero] at h
    have hw : wittMvpolyRingHomDef p (aux_sym_7932 p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [wittMvpolyRingHomDef, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, aux_sym_3375, aux_sym_3753, aux_sym_8921, h_step_17180⟩ :=
    (aux_sym_6476 p (aux_sym_7932 p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : AuxNs793.AuxStruct29 p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, aux_sym_974 := hn, aux_sym_7896 := hc, fld_2196 := hk',
      mvpoly_fld_7 := hden, num_le := hnum, fld_1432 := hρ, fld_854 := hτ, fld_988 := h0, T := T,
      aux_sym_2474 := aux_sym_3375, T_one := by rw [aux_sym_3753, mul_one],
      aux_sym_1176 := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using aux_sym_8921 ω t₀ δ A ht₀ hω hA,
      fld_2498 := fun b A hb hA hV => by simpa [aux_sym_8070, aux_sym_8787] using h_step_17180 b A hb hA hV,
      aux_sym_6574 := (aux_sym_6476 p (aux_sym_7932 p) n).2.2.2.1, aux_sym_10562 := aux_sym_10562, aux_sym_7162 := aux_sym_7162 }
  obtain ⟨𝒞, h𝒞⟩ := D.submodule_exists_lem h_step_27413
  have h_step_3455 : ∀ a ≤ D.len, D.AuxNs4199 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.of_submodule_lem_7 𝒞 h𝒞
    | succ a ih => exact fun ha => D.of_submodule_lem_32 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.coeff_eval_eq_zero_of_submodule_lem 𝒞 h𝒞 (h_step_3455 _ le_rfl) x hx h_step_12634

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs5676 aux_sym_311 auxDef_230)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open Fintype (card)
open aux_sym_5167.aux_sym_10058

namespace AuxNs4675

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  {n : ℕ}

private theorem aux_le_lem_5885 (hL : aux_sym_280.wittPrimeDef_11) (x : η → WittVector p S) (a b : ℝ) :
    aux_sym_280.submoduleDef_114 p K n x a * aux_sym_280.submoduleDef_114 p K n x b ≤ aux_sym_280.submoduleDef_114 p K n x (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hL p K n η S x).2.2.1 a b _ _ hy hz

private theorem le_of_witt_submodule_lem_3 (hL : aux_sym_280.wittPrimeDef_11) (x : η → WittVector p S)
    (M : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : M ≤ M * aux_sym_280.submoduleDef_114 p K n x a := fun m hm => by
  simpa using Submodule.mul_mem_mul hm ((hL p K n η S x).1 ha (hL p K n η S x).2.1)

omit [CharP K p] in
private theorem le_of_witt_lem_6 {κ : Type} (r : κ → WittVector p S) {k k' : ℕ} (h : k ≤ k') :
    submoduleDef_112 p K n k r ≤ submoduleDef_112 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ =>
    aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans (by exact_mod_cast h))

private theorem aux_le_lem_122 {g k : ℕ} (hk : k ≤ g) :
    (g + 2) ^ 8 * k + (g + 2) ^ 8 * k + (g + 2) ^ 12 ≤ (g + 2) ^ 20 := by
  have h1 : (g + 2) ^ 8 * k ≤ (g + 2) ^ 12 :=
    calc (g + 2) ^ 8 * k ≤ (g + 2) ^ 8 * (g + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (g + 2) ^ 9 := (pow_succ _ _).symm
      _ ≤ (g + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 20 :=
    calc 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 8 * (g + 2) ^ 12 :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 8))
      _ = (g + 2) ^ 20 := by rw [← pow_add]
  linarith

end AuxNs4675

open AuxNs4675 in
theorem aux_lem_26415 : AuxNs4675 := by
  intro hL aux_sym_8661 γ ι ζ φ μ κ _ _ _ _ _ _ 𝒜 n k len g aux_sym_425 den cof num ρ' hn hP hg hsize hb h_step_39170 p _
    c' c hc hchain τ s s' hτ k' hk' S _ _ x E hE hnum 𝒪 𝓡
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) S).injective p
  obtain ⟨t, aux_sym_9728, u, hX, h_step_10826, hu, ht, h_step_14744, hus, hDs, h_step_42946, -, h_step_248⟩ :=
    witt_of_prime_card_lem hL 𝒜 n k g den cof num hn hP hg hsize hb p c' c hc S (x ∘ .inl) E hE
  obtain ⟨𝒞, h0, aux_sym_5024, hlast⟩ := hchain S t aux_sym_9728 h_step_10826
  let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (aux_sym_7932 p) S) (c a)
  let J := aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y
  let h_step_32596 := aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n (fun o : Option ι => o.elim aux_sym_9728 t) k
  let h_step_4342 := submoduleDef_112 p (aux_sym_7932 p) n k fun i => aux_sym_636 cS t (𝒜.ρ i)
  obtain ⟨hmono, -, -, -, -, -, -, hsub⟩ := hL p (aux_sym_7932 p) n _ S y
  have h_step_5822 : k ≤ g := by omega
  have h_step_16314 : (g + 2) ^ 20 ≤ k' := hk'
  have hsum := aux_le_lem_122 h_step_5822
  have hA : (g + 2) ^ 8 * k + (g + 2) ^ 8 * k ≤ k' :=
    (Nat.le_add_right _ _).trans (hsum.trans h_step_16314)
  have h_step_30216 : g ≤ k' := (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num) _).trans h_step_16314)
  have hO : h_step_32596 ≤ J (((g + 2) ^ 8 * k : ℕ) : ℝ) := by
    have := hsub (Option ι) (fun o => o.elim aux_sym_9728 t) ((g + 2) ^ 8) k fun o => by
      cases o; exacts [h_step_14744, ht _]
    simpa using this
  have hρ : ∀ i, aux_sym_636 cS t (𝒜.ρ i) = wittMvpolyRingHomDef p (aux_sym_7932 p) (x ∘ .inl) (specialize c' (ρ' i)) * u := by
    intro i
    rw [aux_sym_309.AuxNs6365.witt_alg_hom_of_mvpoly_lem_5, h_step_39170 (WittVector p S)
      (fun a => WittVector.map (algebraMap (aux_sym_7932 p) S) (c' a)) (x ∘ .inl) cS t
      (fun a => by rw [hc a, map_mul]) hX i]
    linear_combination (-aux_sym_636 cS t (𝒜.ρ i)) * hu
  have hR : h_step_4342 ≤ 𝓡 * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
    (congrArg (fun r => submoduleDef_112 p (aux_sym_7932 p) n k r) (funext hρ)).le.trans
      ((aux_le_lem_467 hL _ _ u hus k).trans (mul_le_mul' (le_of_witt_lem_6 _ (h_step_5822.trans h_step_30216)) le_rfl))
  have hc0 : (0 : ℝ) ≤ (((g + 2) ^ 8 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ C : Submodule (aux_sym_7932 p) S, (C ⊔ h_step_4342) * h_step_32596 ≤
      (C ⊔ 𝓡) * J ((((g + 2) ^ 8 * k : ℕ) : ℝ) + (((g + 2) ^ 8 * k : ℕ) : ℝ)) := fun C =>
    calc (C ⊔ h_step_4342) * h_step_32596
        ≤ (C ⊔ 𝓡) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
          mul_le_mul' (sup_le ((le_of_witt_submodule_lem_3 hL _ C hc0).trans (mul_le_mul' le_sup_left le_rfl))
            (hR.trans (mul_le_mul' le_sup_right le_rfl))) hO
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (aux_le_lem_5885 hL _ _ _)
  have h_step_22851 : ∀ C : Submodule (aux_sym_7932 p) S,
      (C ⊔ h_step_4342) * h_step_32596 * J (((g + 2) ^ 12 : ℕ) : ℝ) ≤ (C ⊔ 𝓡) * 𝒪 := by
    intro C
    refine (mul_le_mul' (key C) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((aux_le_lem_5885 hL _ _ _).trans (hmono ?_))
    exact_mod_cast hsum.trans h_step_16314
  refine ⟨𝒞, h0, fun a ha => ⟨(aux_sym_5024 a ha).1.trans (hO.trans (hmono ?_)), fun q hq => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans hA
  · obtain ⟨P, R, h_step_14665, h_step_13890, h_step_52766, h_step_38416, hPR⟩ := submodule_option_mem_of_witt_lem aux_sym_8661 𝒜 n k g den cof num hn hP hg
      hb p c' c hc τ s s' hτ k' h_step_16314 S x E hE hnum t aux_sym_9728 hX h_step_10826 hDs h_step_248 (aux_sym_425 a) q
      ((𝒞 a ⊔ h_step_4342) * h_step_32596) fun f => (aux_sym_5024 a ha).2 f hq
    exact ⟨P, R, h_step_14665, h_step_13890, h_step_52766, sup_le_sup_left (h_step_22851 _) _ h_step_38416, h_step_22851 _ hPR⟩
  · refine ((key _).trans (mul_le_mul' le_rfl (hmono ?_))) hlast
    exact_mod_cast hA

end aux_sym_5167.AuxNs1036

end
