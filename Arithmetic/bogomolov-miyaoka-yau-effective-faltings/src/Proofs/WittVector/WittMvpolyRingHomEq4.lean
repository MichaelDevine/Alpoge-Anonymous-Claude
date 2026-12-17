module
public import Proofs.WittVector.WittMvpolyRingHom7

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs5079
open MvPolynomial aux_sym_6310

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem aux_eq_lem_7971 (a b : aux_sym_87 dep) : aux_sym_8248 p (a + b) = aux_sym_8248 p a + aux_sym_8248 p b :=
  funext fun _ => map_add _ a b

theorem aux_lem_9788 : aux_sym_8248 p (0 : aux_sym_87 dep) = 0 :=
  funext fun _ => map_zero _

theorem finsupp_eq_lem_24 (v : aux_sym_384 dep) (l : ι) :
    aux_sym_8248 p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 :=
  MvpolyPolyNs22.finsupp_eq_lem_10 _ v

variable (p dep K) in
def aux_sym_3532 (l : ι) : aux_sym_6440 (AuxStruct4 (AuxStruct4 K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((aux_sym_8248 p a l + aux_sym_8248 p I l : ℕ) : ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha
      add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [MvpolyPolyNs22.eq_zero_of_mvpoly_lem_23 ha, aux_lem_9788]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', aux_eq_lem_7971, aux_eq_lem_7971]
    simp only [Pi.add_apply]
    push_cast
    ring

theorem aux_mem_lem_48 (l : ι) (I a : aux_sym_87 dep) (c : K) :
    (monomial I (monomial a c) : AuxStruct4 (AuxStruct4 K dep) dep) ∈ (aux_sym_3532 p dep K l).F (aux_sym_8248 p a l + aux_sym_8248 p I l : ℕ) := by
  intro I' a' ha
  rw [coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  · simp at ha

variable [Fact p.Prime]

theorem aux_eq_lem_5453 (l : ι) (v : aux_sym_384 dep) :
    aux_sym_1175 p dep K (X v) ∈ (aux_sym_3532 p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have aux_sym_8921 : ∀ t : aux_sym_384 dep, ((aux_sym_8248 p (Finsupp.single t 1) l : ℕ) : ℤ) =
      (if t.1.1 = l then 1 else 0) * (p : ℤ) ^ t.1.2 := by
    intro t
    rw [finsupp_eq_lem_24]
    split_ifs <;> simp
  have hw : aux_sym_3264 (aux_sym_3532 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : AuxStruct4 K dep →+* AuxStruct4 (AuxStruct4 K dep) dep) (aux_sym_3790 p dep K v.1.1)) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := aux_mem_lem_48 (p := p) l 0 (Finsupp.single (auxDef_156 _ i hi') 1) (1 : K)
    rw [aux_lem_9788, Pi.zero_apply, add_zero, aux_sym_8921] at h
    rw [WittVector.map_coeff, coeff_eq_lem_45 hi']
    exact h
  have he : aux_sym_3264 (aux_sym_3532 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2 (aux_sym_3790 p dep (AuxStruct4 K dep) v.1.1) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := aux_mem_lem_48 (p := p) l (Finsupp.single (auxDef_156 _ i hi') 1) 0 (1 : K)
    rw [aux_lem_9788, Pi.zero_apply, zero_add, aux_sym_8921] at h
    rw [coeff_eq_lem_45 hi']
    exact h
  have h := (hw.add he) v.1.2 le_rfl
  rw [witt_ring_hom_lem_10]
  convert h using 2
  split_ifs <;> simp

theorem aux_mem_lem_560 (l : ι) (b : aux_sym_87 dep) (c : K) :
    aux_sym_1175 p dep K (monomial b c) ∈ (aux_sym_3532 p dep K l).F (aux_sym_8248 p b l) := by
  have hC : ∀ c : K, algebraMap K (AuxStruct4 (AuxStruct4 K dep) dep) c ∈ (aux_sym_3532 p dep K l).F 0 := fun c => by
    have h := aux_mem_lem_48 (p := p) l (0 : aux_sym_87 dep) 0 c
    rw [aux_lem_9788] at h
    exact h
  rw [aeval_unique (aux_sym_1175 p dep K)]
  refine aux_sym_6440.aeval_of_mvpoly_lem _ hC (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => aux_eq_lem_5453 l v) fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact finsupp_eq_lem_164 b

theorem eq_of_coeff_lem {I a : aux_sym_87 dep} {Q : AuxStruct4 K dep} (ha : a ∈ ((aux_sym_1175 p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, aux_sym_8248 p b = aux_sym_8248 p a + aux_sym_8248 p I := by
  rw [Q.as_sum, map_sum, coeff_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (aux_mem_lem_560 l b _ I a hab).symm

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs5079
