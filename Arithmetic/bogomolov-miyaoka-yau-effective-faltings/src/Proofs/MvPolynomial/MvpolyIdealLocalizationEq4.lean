import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix44
noncomputable section
namespace aux_sym_5167.aux_sym_7037.MvpolyIdealNs14
open MvPolynomial V.aux_sym_956 AuxNs5782

theorem ring_hom_eq_lem_19 {ι K K' : Type} [Field K] [Field K'] (w : ι → K) (w' : ι → K') (h : aux_sym_7037.aux_sym_7859 w w') :
    ∃ (K0 : Type) (_ : Field K0) (φ : K0 →+* K) (ψ : K0 →+* K') (g : ι → K0), φ ∘ g = w ∧ ψ ∘ g = w' := by
  let f : MvPolynomial ι ℤ →+* K := (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom
  let I := RingHom.ker f
  have hI : ∀ q ∈ I, (aeval w' : MvPolynomial ι ℤ →ₐ[ℤ] K').toRingHom q = 0 := fun q hq =>
    (h q).1 (RingHom.mem_ker.1 hq)
  let aux_sym_7167 : MvPolynomial ι ℤ ⧸ I →+* K := RingHom.kerLift f
  have h1 : Function.Injective aux_sym_7167 := RingHom.kerLift_injective f
  let aux_sym_4350 : MvPolynomial ι ℤ ⧸ I →+* K' := Ideal.Quotient.lift I _ hI
  have h2 : Function.Injective aux_sym_4350 := by
    refine (injective_iff_map_eq_zero aux_sym_4350).2 fun a ha => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hq : aeval w' q = 0 := ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((h q).2 hq))
  let _ : IsDomain (MvPolynomial ι ℤ ⧸ I) := h1.isDomain aux_sym_7167
  refine ⟨FractionRing (MvPolynomial ι ℤ ⧸ I), inferInstance, IsFractionRing.lift h1, IsFractionRing.lift h2,
    fun i => algebraMap _ _ (Ideal.Quotient.mk I (X i)), ?_, ?_⟩
  · funext i
    show IsFractionRing.lift h1 (algebraMap _ _ (Ideal.Quotient.mk I (X i))) = w i
    rw [IsFractionRing.lift_algebraMap]
    exact (RingHom.kerLift_mk f (X i)).trans (aeval_X w i)
  · funext i
    show IsFractionRing.lift h2 (algebraMap _ _ (Ideal.Quotient.mk I (X i))) = w' i
    rw [IsFractionRing.lift_algebraMap]
    exact (Ideal.Quotient.lift_mk I _ hI).trans (aeval_X w' i)

theorem aux_eq_lem_13763 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : AuxNs44) :
    φ (p.val x) = p.val (φ ∘ x) := by
  unfold AuxNs44.val
  rw [map_list_sum]
  simp [List.map_map, map_list_prod, Function.comp_def, apply_ite]

theorem aux_eq_lem_8798 {R S : Type} (φ : R → S) (a : R) (x : ℕ → R) : φ ∘ aux_decl_83 a x = aux_decl_83 (φ a) (φ ∘ x) := by
  funext i
  cases i <;> rfl

theorem aeval_lem_43 {ι R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (a : ι → R) (q : MvPolynomial ι ℤ) :
    aeval (φ ∘ a) q = φ (aeval a q) := by
  simp only [aeval_def, MvPolynomial.eval₂_comp_left, Function.comp_def]
  congr 1
  exact RingHom.ext_int _ _

def auxDef_10885 {k : Type} [Field k] (r n N : ℕ) (x γ : ℕ → k) (τ f : k) : Prop :=
  ∀ l < r, ∀ i < r, ∀ e ≤ 1, x (2 * l + 1) = 0 ∨ aux_sym_7037.AuxNs306 N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n)
    fun u => if u % 2 = 0 then γ (u / 2) else aux_sym_7037.aux_sym_23 r x u / x (2 * l + 1)

theorem aux_iff_lem_46 {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (n N : ℕ) (γ : ℕ → k) (τ : k) :
    aux_sym_7037.auxDef_55 r x n N γ τ ↔ ∃ f, f ≠ 0 ∧ auxDef_10885 r n N x γ τ f := Iff.rfl

theorem iff_of_ring_hom_lem_30 (aux_sym_5538 : aux_sym_7037.RingHomStruct3) {k k' : Type} [Field k] [Field k'] (φ : k →+* k') (r n N : ℕ)
    (x γ : ℕ → k) (τ f : k) : auxDef_10885 r n N (φ ∘ x) (φ ∘ γ) (φ τ) (φ f) ↔ auxDef_10885 r n N x γ τ f := by
  have key : ∀ l i e : ℕ, ((φ ∘ x) (2 * l + 1) = 0 ∨ aux_sym_7037.AuxNs306 N (φ f * (φ ∘ x) (2 * i) ^ n * φ τ ^ e /
      (φ ∘ x) (2 * l + 1) ^ n) fun u => if u % 2 = 0 then (φ ∘ γ) (u / 2) else
        aux_sym_7037.aux_sym_23 r (φ ∘ x) u / (φ ∘ x) (2 * l + 1)) ↔ (x (2 * l + 1) = 0 ∨ aux_sym_7037.AuxNs306 N
          (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) fun u => if u % 2 = 0 then γ (u / 2) else
            aux_sym_7037.aux_sym_23 r x u / x (2 * l + 1)) := by
    intro l i e
    have hy : φ f * (φ ∘ x) (2 * i) ^ n * φ τ ^ e / (φ ∘ x) (2 * l + 1) ^ n =
        φ (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) := by simp [map_div₀]
    have hz : (fun u => if u % 2 = 0 then (φ ∘ γ) (u / 2) else aux_sym_7037.aux_sym_23 r (φ ∘ x) u / (φ ∘ x) (2 * l + 1)) =
        φ ∘ fun u => if u % 2 = 0 then γ (u / 2) else aux_sym_7037.aux_sym_23 r x u / x (2 * l + 1) := by
      funext u
      simp only [Function.comp_apply, aux_sym_7037.aux_sym_23]
      split_ifs <;> simp [map_div₀]
    rw [hy, hz, aux_sym_5538.map, Function.comp_apply, map_eq_zero]
  unfold auxDef_10885
  simp only [key]

theorem aux_lem_20591 (aux_sym_5538 : aux_sym_7037.RingHomStruct3) {k : Type} [Field k] {r n N N' : ℕ} {x γ : ℕ → k} {τ : k} (h : N ≤ N')
    (hn : aux_sym_7037.auxDef_55 r x n N γ τ) : aux_sym_7037.auxDef_55 r x n N' γ τ := by
  obtain ⟨f, hf, hb⟩ := hn
  exact ⟨f, hf, fun l hl i hi e he => (hb l hl i hi e he).imp_right (aux_sym_5538.mono h)⟩

theorem iff_of_complex_list_lem_5 (E : List AuxNs44) (r : ℕ) (x : ℕ → ℂ) : aux_sym_7037.Proj E r (aux_sym_7037.aux_sym_23 r x) ↔ aux_sym_7037.Proj E r x := by
  show (∃ y, _) ↔ ∃ y, _
  refine exists_congr fun y => ?_
  have e : (fun i => if i < 2 * r then aux_sym_7037.aux_sym_23 r x i else y i) = fun i => if i < 2 * r then x i else y i := by
    funext i
    unfold aux_sym_7037.aux_sym_23
    split_ifs <;> rfl
  rw [e]

end aux_sym_5167.aux_sym_7037.MvpolyIdealNs14
