import Proofs.IntermediateField.IntermediateFieldMatrixFinrank12
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs64.aux_sym_9214
open aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 MulAction

theorem aux_sym_175 {G : Type} [Group G] {Γ : Subgroup G} {𝓗 : Set G} {p : ℕ} (hp : p.Prime) (nb : aux_sym_2733 Γ 𝓗 p) :
    (∀ β ∈ 𝓗, (Γ.comap (MulAut.conj β⁻¹).toMonoidHom).relIndex Γ ≤ p + 1) ∧ ∃ (ι : Type) (_ : Finite ι) (b : ι → G) (K : Subgroup Γ),
      K.Normal ∧ (∀ γ : Γ, (∀ i, (b i)⁻¹ * γ * b i ∈ Γ) → γ ∈ K) ∧ (∀ γ ∈ K, ∀ β ∈ 𝓗, β⁻¹ * γ.1 * β ∈ Γ) ∧ (p ∣ K.index →
        ∀ N : Subgroup Γ, N.Normal → ¬ p ∣ N.index → ∀ β ∈ 𝓗, ∀ β' ∈ 𝓗, ∃ γ ∈ N, β⁻¹ * γ.1 * β' ∈ Γ) := by
  classical
  obtain ⟨h, S, cS, hS⟩ := nb
  let Ω : SubMulAction Γ (G ⧸ Γ) := ⟨QuotientGroup.mk '' 𝓗, by rintro γ _ ⟨β, b, rfl⟩; exact ⟨_, (h β b).2.1 γ γ.2, rfl⟩⟩
  have q : ∀ (γ : Γ) (β β' : G), γ • (β' : G ⧸ Γ) = β ↔ β⁻¹ * γ * β' ∈ Γ := fun γ β β' => by
    rw [eq_comm, mul_assoc]; exact QuotientGroup.eq
  have sub : (Ω : Set (G ⧸ Γ)) ⊆ (S.image (QuotientGroup.mk : G → G ⧸ Γ) : Finset _) := by
    rintro _ ⟨β, b, rfl⟩
    obtain ⟨t, ht, e⟩ := hS β b
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, ht, QuotientGroup.eq.2 e⟩)
  have fin : (Ω : Set (G ⧸ Γ)).Finite := (Finset.finite_toSet _).subset sub
  have c : (Ω : Set (G ⧸ Γ)).ncard ≤ p + 1 :=
    (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans cS)
  haveI : Fintype Ω := fin.fintype
  have c' : Fintype.card Ω ≤ p + 1 := (Nat.card_eq_fintype_card (α := Ω)).symm.trans_le c
  choose b hb aux_sym_8738 using fun ω : Ω => ω.2
  refine ⟨fun β m => ?_, Ω, inferInstance, b, (toPermHom Γ Ω).ker, inferInstance, fun γ a => Equiv.ext fun ω => Subtype.ext ?_,
    fun γ a β m => (q _ _ _).1 (congrArg Subtype.val (DFunLike.congr_fun a (⟨β, β, m, rfl⟩ : Ω))), fun d N n nd β m β' m' => ?_⟩
  · rw [Subgroup.relIndex, show Subgroup.subgroupOf _ Γ = stabilizer Γ (β : G ⧸ Γ) from Subgroup.ext fun γ => by
      rw [mem_stabilizer_iff, q]; simp [Subgroup.mem_subgroupOf], index_stabilizer]
    exact (Set.ncard_le_ncard (by rintro _ ⟨γ, rfl⟩; exact Ω.smul_mem γ ⟨β, m, rfl⟩) fin).trans c
  · show γ • ω.1 = ω.1
    rw [← aux_sym_8738 ω, q]; exact a ω
  haveI := Fact.mk hp
  rw [Subgroup.index_ker] at d
  obtain ⟨⟨_, γ, rfl⟩, o⟩ := exists_prime_orderOf_dvd_card' p d
  rw [← Subgroup.orderOf_coe] at o
  have aux_sym_7757 := N.pow_index_mem γ
  have o' : orderOf (toPermHom Γ Ω (γ ^ N.index)) = p := by
    rw [map_pow, Nat.Coprime.orderOf_pow (by rw [o]; exact (Nat.Prime.coprime_iff_not_dvd hp).2 nd), o]
  generalize γ ^ N.index = g at aux_sym_7757 o'
  have aux_sym_1371 := Equiv.Perm.isCycle_of_prime_order (o' ▸ hp : (orderOf (toPermHom Γ Ω g)).Prime)
    (((Finset.card_le_univ _).trans c').trans_lt (by have := hp.two_le; omega))
  have one : ∀ ω ω' : Ω, g • ω = ω → g • ω' = ω' → ω = ω' := fun ω ω' a a' =>
    Finset.card_le_one.1 (show (toPermHom Γ Ω g).supportᶜ.card ≤ 1 by rw [Finset.card_compl, ← aux_sym_1371.orderOf, o']; omega) ω
      (Finset.mem_compl.2 (Equiv.Perm.notMem_support.2 a)) ω' (Finset.mem_compl.2 (Equiv.Perm.notMem_support.2 a'))
  have mv : ∀ ω : Ω, ∃ a ∈ N, g • a • ω ≠ a • ω := fun ω => by_contra fun ne => by
    simp only [not_exists, not_and, not_not] at ne
    have f : g • ω = ω := by simpa using ne 1 N.one_mem
    obtain ⟨c, hc, aux_sym_6833⟩ := (h _ (hb ω)).2.2
    have := one _ _ (ne _ (n.conj_mem' g aux_sym_7757 ⟨c, hc⟩)) f
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
    exact aux_sym_6833 ((q ⟨c, hc⟩ _ _).1 (by rw [aux_sym_8738]; exact congrArg Subtype.val (one _ _ this f)))
  obtain ⟨a, ha, u⟩ := mv ⟨_, β, m, rfl⟩
  obtain ⟨a', ha', u'⟩ := mv ⟨_, β', m', rfl⟩
  obtain ⟨i, e⟩ := aux_sym_1371.exists_pow_eq u' u
  rw [← map_pow] at e
  refine ⟨a⁻¹ * g ^ i * a', N.mul_mem (N.mul_mem (N.inv_mem ha) (N.pow_mem aux_sym_7757 i)) ha', (q _ _ _).1 ?_⟩
  rw [mul_smul, mul_smul, inv_smul_eq_iff]
  exact congrArg Subtype.val e
theorem of_complex_lem_161 {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {γ : T.G} (h : γ ∈ m.Γ) {x : T.X} (a : m.aux_sym_3628 V x) : m.aux_sym_3628 V (γ • x) := by
  have : ∀ f ∈ m.A V ⊤, T.ev (γ • x) f = T.ev x f := fun f b => by rw [← T.aux_sym_2867 γ f x, m.aux_mem_lem_2490 b γ h]
  simpa only [aux_sym_6412.aux_sym_3628, this _ (m.aux_mem_lem_1810 V _), this _ (m.aux_mem_lem_1651 V _)] using a
theorem aux_sym_10015 (aux_sym_5325 : auxDef_9884) (div : auxDef_9282) (pf : aux_sym_7729) : auxDef_13267 := fun T m _ V p κ _ _ _ r _ aux_sym_1573 _ aux_sym_3555 _ can aux_sym_1588 𝓗 nb δ hδ s x sq aux_sym_8367 sl => by
  obtain ⟨aux_sym_9982, ι, _, b, K, n, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_175 aux_sym_1573.1 nb
  obtain ⟨Φ, pb⟩ := (aux_sym_5325 T).2.2 s δ sq
  obtain ⟨Φ', pb'⟩ := (aux_sym_5325 T).2.2 s δ⁻¹ sq
  have cr : aux_sym_2857 m m V p s δ Φ := ⟨⟨can, aux_sym_1573, aux_sym_1573, aux_sym_1588⟩, ⟨pb, sq, aux_sym_8367⟩, aux_sym_9982 δ hδ⟩
  have e : (K.map m.Γ.subtype).subgroupOf m.Γ = K := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective K
  have d := div T m m V p s δ Φ x cr sl (K.map m.Γ.subtype) ((T.up _ (m.i_inf_mem_of_subgroup_lem
    (fun i => m.Γ.map (MulAut.conj (b i)).toMonoidHom) fun i => (T.up _ m.op.1).2.2 _)).1 _ fun γ h => ⟨⟨γ, h.1⟩, aux_sym_5336 _ fun i => by
      obtain ⟨a, ha, w⟩ := Subgroup.mem_iInf.1 h.2 i
      show (b i)⁻¹ * γ * b i ∈ _
      rw [← w]; simpa [mul_assoc] using ha, rfl⟩) (e.symm ▸ n) (by rintro _ ⟨γ, h, rfl⟩ _; exact aux_sym_5555 γ h δ hδ)
  rw [Subgroup.relIndex, e] at d
  refine ⟨?_, fun N _ n nd β h β' h' => let ⟨γ, a, c⟩ := aux_sym_3657 d _ n nd β h β' h'; ⟨γ, a, c⟩⟩
  obtain ⟨γ, -, c⟩ := aux_sym_3657 d ⊤ inferInstance (by rw [Subgroup.index_top]; exact aux_sym_1573.1.not_dvd_one) _ (nb.1 δ hδ).1 δ hδ
  refine ⟨Φ, pf T m m V p κ κ r r aux_sym_1573 aux_sym_1573 aux_sym_3555 aux_sym_3555 s δ Φ s Φ' x _ cr ⟨cr.1, ⟨pb', sq, aux_sym_8367⟩, aux_sym_9982 _ (nb.1 δ hδ).1⟩ sl ⟨of_complex_lem_161 c sl.1, ?_⟩⟩
  rw [← mul_smul δ⁻¹, show δ⁻¹ * (δ⁻¹⁻¹ * γ * δ) = γ * δ by group, mul_smul, ← T.aux_sym_1126]
  exact of_complex_lem_161 γ.2 sl.2

end aux_sym_6671.AuxNs64.aux_sym_9214
