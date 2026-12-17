import Proofs.MvPolynomial.MvpolyMatrixDet128

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace aux_sym_7646.MvpolyIdealNs8
variable {N p : ℕ} {A J : Type} [CommRing A]

def aux_sym_4537 (e : ℕ) (G : J → aux_sym_123 N A) (ξ : Fin p → J → aux_sym_123 N A) :
    (Fin N × Fin N × Fin N) ⊕ (J × Fin N) → Fin p ⊕ (Fin N × Fin N) → aux_sym_123 N A
  | .inl _, .inl _ => 0
  | .inl a, .inr b => (if b = (a.1, a.2.1) then X a.2.2 ^ e else 0) - (if b = (a.1, a.2.2) then X a.2.1 ^ e else 0)
  | .inr a, .inl s => -(X a.2 ^ e * ξ s a.1)
  | .inr a, .inr b => if b.2 = a.2 then pderiv b.1 (G a.1) else 0

section
variable (e : ℕ) (G : J → aux_sym_123 N A) (ξ : Fin p → J → aux_sym_123 N A)

theorem aux_eq_lem_3434 {B : Type} [CommRing B] (φ : A →+* B) (a : (Fin N × Fin N × Fin N) ⊕ (J × Fin N))
    (b : Fin p ⊕ (Fin N × Fin N)) : map φ (aux_sym_4537 e G ξ a b) = aux_sym_4537 e (aux_sym_10091 φ G) (fun s => aux_sym_10091 φ (ξ s)) a b := by
  rcases a with a | a <;> rcases b with b | b <;> simp [aux_sym_4537, aux_sym_10091, apply_ite (map φ), pderiv_map]

theorem aux_sym_1851 (g : Fin p ⊕ (Fin N × Fin N) → aux_sym_123 N A) (i m m' : Fin N) :
    ∑ b, aux_sym_4537 e G ξ (.inl (i, m, m')) b * g b = X m' ^ e * g (.inr (i, m)) - X m ^ e * g (.inr (i, m')) := by
  simp only [aux_sym_4537, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, sub_mul, Finset.sum_sub_distrib, ite_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem aux_sym_7868 (g : Fin p ⊕ (Fin N × Fin N) → aux_sym_123 N A) (v : Fin p → A) (h : ∀ s, g (.inl s) = C (v s)) (j : J) (m : Fin N) :
    ∑ b, aux_sym_4537 e G ξ (.inr (j, m)) b * g b = ∑ i, pderiv i (G j) * g (.inr (i, m)) - X m ^ e * (∑ s, v s • ξ s) j := by
  simp only [aux_sym_4537, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul, h, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
  rw [neg_add_eq_sub]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => by ring)
end

theorem const {f : aux_sym_123 N A} (h : f.IsHomogeneous 0) : ∃ a, f = C a :=
  ⟨_, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h.totalDegree_le)⟩

theorem hom {d e : ℕ} {F f : aux_sym_123 N A} (h : F.IsHomogeneous d) (h' : f.IsHomogeneous (e + 1)) (i : Fin N) :
    (pderiv i F * f).IsHomogeneous (e + d) := by
  rcases d with _ | d
  · obtain ⟨a, rfl⟩ := const h
    rw [pderiv_C, zero_mul]
    exact isHomogeneous_zero _ _ _
  · have := (h.pderiv (i := i)).mul h'
    rwa [show d + 1 - 1 + (e + 1) = e + (d + 1) by omega] at this

theorem aux_sym_217 (aux_sym_6682 : idealRingHomEvalDef_2) {L : Type} [Field L] {d e₀ : ℕ} {G η : J → aux_sym_123 N L} (hG : ∀ j, (G j).IsHomogeneous d)
    (hη : ∀ j, (η j).IsHomogeneous d) (reg : idealDef_101 e₀ (gen G)) (h : aux_sym_57 G η) :
    ∃ f : Fin N → Fin N → aux_sym_123 N L, (∀ i m, (f i m).IsHomogeneous (e₀ + 1)) ∧
      (∀ i m m', X m' ^ e₀ * f i m - X m ^ e₀ * f i m' ∈ gen G) ∧
      ∀ j m, ∑ i, pderiv i (G j) * f i m - X m ^ e₀ * η j ∈ gen G := by
  obtain ⟨e, g, g1, g2, aux_sym_8244⟩ := h
  obtain ⟨-, s2, -⟩ := aux_sym_6682 N L (gen G)
  have a : ∀ i m, ∃ f : aux_sym_123 N L, f.IsHomogeneous (e₀ + 1) ∧ ∀ l, X m ^ e₀ * g i l - X l ^ e * f ∈ aux_decl_279 (gen G) := fun i m => by
    refine (reg (e₀ + 1) (Nat.le_succ _)).2 e (fun l => X m ^ e₀ * g i l) (fun l => ?_) fun l l' => ?_
    · have := (isHomogeneous_X_pow m e₀).mul (g1 i l)
      rwa [show e₀ + (e + 1) = e + (e₀ + 1) by omega] at this
    · have := (aux_decl_279 (gen G)).mul_mem_left (X m ^ e₀) (g2 i l l')
      rwa [mul_sub, mul_left_comm, mul_left_comm (X m ^ e₀)] at this
  choose f f1 f2 using a
  have b : ∀ k, ∀ w : aux_sym_123 N L, w.IsHomogeneous (e₀ + k) → (∀ l, X l ^ e * w ∈ aux_decl_279 (gen G)) → w ∈ gen G := fun k w h1 h2 =>
    (reg _ (Nat.le_add_right _ k)).1 w h1 (s2.le (show aux_sym_305 (aux_decl_279 (gen G)) w from fun l => ⟨e, h2 l⟩))
  refine ⟨f, f1, fun i m m' => b (e₀ + 1) _ (((isHomogeneous_X_pow m' e₀).mul (f1 i m)).sub
    ((isHomogeneous_X_pow m e₀).mul (f1 i m'))) fun l => ?_, fun j m => b d _ ((IsHomogeneous.sum _ _ _ fun i _ =>
      hom (hG j) (f1 i m) i).sub ((isHomogeneous_X_pow m e₀).mul (hη j))) fun l => ?_⟩
  · have := Ideal.sub_mem _ (Ideal.mul_mem_left _ (X m ^ e₀) (f2 i m' l)) (Ideal.mul_mem_left _ (X m' ^ e₀) (f2 i m l))
    convert this using 1
    ring
  · have := Ideal.sub_mem _ ((aux_decl_279 (gen G)).mul_mem_left (X m ^ e₀) (aux_sym_8244 j l))
      (Ideal.sum_mem _ fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (pderiv i (G j)) (f2 i m l))
    convert this using 1
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (pderiv _ (G j))]
    ring

theorem aux_sym_1167 (aux_sym_6682 : idealRingHomEvalDef_2) (gb : mvpolyRingHomEvalDef_6) (aux_sym_4919 : sumDef_155) (aux_sym_5923 : aux_sym_8954) [IsDomain A] [CharZero A] [Fintype J] {d : ℕ}
    {E : Type} [Field E] (ι : A →+* E) (inj : Function.Injective ι) (G : J → aux_sym_123 N A) (ξ : Fin p → J → aux_sym_123 N A)
    (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ i j, (ξ i j).IsHomogeneous d)
    (h : ∀ v : Fin p → E, aux_sym_57 (aux_sym_10091 ι G) (∑ i, v i • aux_sym_10091 ι (ξ i)) → v = 0) :
    ringHomDef_177 A fun L _ φ => ∀ v : Fin p → L, aux_sym_57 (aux_sym_10091 φ G) (∑ i, v i • aux_sym_10091 φ (ξ i)) → v = 0 := by
  obtain ⟨e, u, u0, hu⟩ := aux_sym_5923 N A J G (fun _ => d) hG
  obtain ⟨q, z, aux_sym_7014, u', h_step_26982, hu'⟩ := aux_sym_4919 N A J _ _ G (fun _ => d) (aux_sym_4537 e G ξ) (Sum.elim (fun _ => 0) fun _ => e + 1) hG
  have z0 : ∀ t s, z t (.inl s) = 0 := fun t s => by
    have m : ∀ a, ∑ b, aux_sym_4537 e (aux_sym_10091 ι G) (fun s => aux_sym_10091 ι (ξ s)) a b * map ι (z t b) ∈ aux_decl_279 (gen (aux_sym_10091 ι G)) := fun a => by
      have := Ideal.mem_map_of_mem (map ι) ((aux_sym_7014 t).2 a)
      rw [← ((gb N A J G).2.2.2 E ι).1, map_sum] at this
      simp only [map_mul, aux_eq_lem_3434] at this
      exact (aux_sym_6682 N E _).1 this
    choose a ha using fun s => const ((aux_sym_7014 t).1 (.inl s))
    have := h (fun s => ι (a s)) ⟨e, fun i l => map ι (z t (.inr (i, l))), fun i l => ((aux_sym_7014 t).1 (.inr (i, l))).map ι,
      fun i l l' => ?_, fun j l => ?_⟩
    · rw [ha, (map_eq_zero_iff ι inj).1 (congrFun this s), map_zero]
    · have := m (.inl (i, l, l'))
      rwa [aux_sym_1851] at this
    · have := m (.inr (j, l))
      rwa [aux_sym_7868 e _ _ (fun b => map ι (z t b)) (fun s => ι (a s)) fun s => by rw [ha, map_C]] at this
  refine ⟨u * u', mul_ne_zero u0 h_step_26982, fun L _ φ hφ v aux_sym_6589 => ?_⟩
  rw [map_mul] at hφ
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := aux_sym_217 aux_sym_6682 (d := d) (fun j => (hG j).map φ) (fun j => by
    rw [Finset.sum_apply]
    exact IsHomogeneous.sum _ _ _ fun i _ => by
      rw [Pi.smul_apply, smul_eq_C_mul]
      exact ((hξ i j).map φ).C_mul _) (hu L φ (left_ne_zero_of_mul hφ)) aux_sym_6589
  obtain ⟨c, hc⟩ := hu' L φ (right_ne_zero_of_mul hφ) (Sum.elim (fun s => C (v s)) fun b => f b.1 b.2) (by
    rintro (s | b)
    · exact isHomogeneous_C _ _
    · exact f1 _ _) (by
    simp only [aux_eq_lem_3434]
    rintro (⟨i, l, l'⟩ | ⟨j, l⟩)
    · rw [aux_sym_1851]
      exact f2 i l l'
    · rw [aux_sym_7868 e _ _ _ v fun s => rfl]
      exact aux_sym_2616 j l)
  funext s
  have := hc (.inl s)
  simp only [z0, map_zero, mul_zero, Finset.sum_const_zero] at this
  exact C_eq_zero.1 this

end aux_sym_7646.MvpolyIdealNs8

namespace aux_sym_7646

theorem aux_lem_29659 : idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → sumDef_155 → aux_sym_8954 → AuxNs4601 := by
  intro aux_sym_6682 gb aux_sym_4919 aux_sym_5923 N d p E J _ _ _ G₀ h_step_30717 hd h
  obtain ⟨S, hS⟩ : ∃ S, S = Subring.closure {c | ∃ j α, c = (G₀ j).coeff α ∨ ∃ i, c = (h_step_30717 i j).coeff α} := ⟨_, rfl⟩
  have up : ∀ f : aux_sym_123 N E, (∀ α, f.coeff α ∈ S) → ∃ f' : aux_sym_123 N S, map S.subtype f' = f := fun f hf =>
    mem_range_map_iff_coeffs_subset.2 fun c hc => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hf α⟩, rfl⟩
  choose G₁ hG using fun j => up (G₀ j) fun α => hS.ge (Subring.subset_closure ⟨j, α, .inl rfl⟩)
  choose ξ₁ hξ using fun i j => up (h_step_30717 i j) fun α => hS.ge (Subring.subset_closure ⟨j, α, .inr ⟨i, rfl⟩⟩)
  have e1 : aux_sym_10091 S.subtype G₁ = G₀ := funext hG
  have e2 : ∀ i, aux_sym_10091 S.subtype (ξ₁ i) = h_step_30717 i := fun i => funext (hξ i)
  obtain ⟨u, u0, hu⟩ := MvpolyIdealNs8.aux_sym_1167 aux_sym_6682 gb aux_sym_4919 aux_sym_5923 (d := d) S.subtype S.subtype_injective G₁ ξ₁
    (fun j => .of_map S.subtype_injective (hG j ▸ (hd j).1))
    (fun i j => .of_map S.subtype_injective (hξ i j ▸ (hd j).2 i)) (by simpa only [e1, e2] using h)
  refine ⟨{(u : E)⁻¹}, Set.finite_singleton _, fun A _ ι G ξ inj hT c1 c2 L _ φ v aux_sym_6589 => ?_⟩
  have le : S ≤ ι.range := hS.le.trans (Subring.closure_le.2 (by
    rintro _ ⟨j, α, rfl | ⟨i, rfl⟩⟩
    · exact ⟨(G j).coeff α, by rw [← c1, aux_sym_10091, coeff_map]⟩
    · exact ⟨(ξ i j).coeff α, by rw [← c2, aux_sym_10091, coeff_map]⟩))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : S →+* A, ι.comp ψ = S.subtype := by
    let e := RingEquiv.ofBijective ι.rangeRestrict ⟨fun a b x => inj (congrArg Subtype.val x), ι.rangeRestrict_surjective⟩
    exact ⟨e.symm.toRingHom.comp (Subring.inclusion le),
      RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion le a))⟩
  have tr : ∀ (F : J → aux_sym_123 N A) (F₁ : J → aux_sym_123 N S), aux_sym_10091 ι F = aux_sym_10091 S.subtype F₁ → aux_sym_10091 (φ.comp ψ) F₁ = aux_sym_10091 φ F := fun F F₁ x =>
    funext fun j => by
      have : map ψ (F₁ j) = F j := map_injective ι inj (by rw [map_map, hψ]; exact (congrFun x j).symm)
      rw [aux_sym_10091, aux_sym_10091, ← map_map, this]
  obtain ⟨a, ha⟩ := hT rfl
  have un : ψ u * a = 1 := inj (by
    rw [map_mul, ha, map_one, show ι (ψ u) = u from RingHom.congr_fun hψ u]
    exact mul_inv_cancel₀ fun x => u0 (Subtype.ext x))
  refine hu L (φ.comp ψ) (left_ne_zero_of_mul_eq_one (b := φ a) ?_) v ?_
  · rw [RingHom.comp_apply, ← map_mul, un, map_one]
  · simpa only [tr G G₁ (c1.trans e1.symm), fun i => tr (ξ i) (ξ₁ i) ((c2 i).trans (e2 i).symm)] using aux_sym_6589

end aux_sym_7646
