import Proofs.Derivation.DerivationEq2
import Proofs.Derivation.DerivationMvpolyMatrixEqZero6
import Proofs.IntermediateField.IntermediateFieldDerivationFinrank3

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5362

open aux_sym_5167.AuxNs6291

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

noncomputable def lift (hP : auxDef_126) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    Derivation ℤ F F :=
  ((hP Ω F X).1 p.1 p.2).exists.choose

theorem eq_of_derivation_lem_3 (hP : auxDef_126) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    AuxNs1031 p.1 (lift hP X p) ∧ lift hP X p X.x = p.2 :=
  ((hP Ω F X).1 p.1 p.2).exists.choose_spec

theorem eq_of_derivation_lem_714 (hP : auxDef_126) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (h : AuxNs1031 d a) : a = lift hP X (d, a X.x) :=
  ((hP Ω F X).1 d (a X.x)).unique ⟨h, rfl⟩ (eq_of_derivation_lem_3 hP X (d, a X.x))

noncomputable def auxDef_12316 (hP : auxDef_126) (X : Frame Ω F) :
    (Derivation ℤ Ω Ω × F) →ₗ[Ω] Derivation ℤ F F where
  toFun := lift hP X
  map_add' p q := by
    refine ((hP Ω F X).1 (p.1 + q.1) (p.2 + q.2)).unique (eq_of_derivation_lem_3 hP X (p + q))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.add_apply, (eq_of_derivation_lem_3 hP X p).1 z, (eq_of_derivation_lem_3 hP X q).1 z,
        Derivation.add_apply, map_add]
    · rw [Derivation.add_apply, (eq_of_derivation_lem_3 hP X p).2, (eq_of_derivation_lem_3 hP X q).2]
  map_smul' c p := by
    show lift hP X (c • p) = c • lift hP X p
    refine ((hP Ω F X).1 (c • p.1) (c • p.2)).unique (eq_of_derivation_lem_3 hP X (c • p))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.smul_apply, (eq_of_derivation_lem_3 hP X p).1 z, Derivation.smul_apply, Algebra.smul_def,
        smul_eq_mul, map_mul]
    · rw [Derivation.smul_apply, (eq_of_derivation_lem_3 hP X p).2]

def derivationSubmoduleDef_6 (hL : AuxNs2638) : Submodule Ω (Derivation ℤ F F) where
  carrier := {a | ∀ Q : aux_sym_9762 Ω F, Q.aux_decl_218 0 (a Q.aux_sym_350)}
  add_mem' {a b} ha hb Q := by
    rw [Derivation.add_apply]
    exact hL.aux_sym_3120 Ω F Q 0 _ _ (ha Q) (hb Q)
  zero_mem' Q := by
    rw [Derivation.zero_apply]
    exact Q.aux_sym_10205 0
  smul_mem' c a ha Q := by
    rw [Derivation.smul_apply, Algebra.smul_def]
    simpa using Q.aux_sym_1014 hL.aux_sym_7194 (Q.aux_sym_1816 hL.fld_124 c) (ha Q)

variable [Algebra ℂ Ω]

noncomputable def aux_sym_1882 (hL : AuxNs2638) (hP : auxDef_126) (X : Frame Ω F) :
    Submodule Ω (derivationSubmoduleComplexDef Ω × F) :=
  (derivationSubmoduleDef_6 hL).comap ((auxDef_12316 hP X).comp ((derivationSubmoduleComplexDef Ω).subtype.prodMap LinearMap.id))

theorem aux_lem_14466 (hL : AuxNs2638) (hP : auxDef_126) (X : Frame Ω F) (p : derivationSubmoduleComplexDef Ω × F) :
    p ∈ aux_sym_1882 hL hP X ↔ lift hP X ((p.1 : Derivation ℤ Ω Ω), p.2) ∈ derivationSubmoduleDef_6 (Ω := Ω) (F := F) hL :=
  Iff.rfl

omit [Algebra ℂ Ω] in
theorem aux_mem_lem_1254 (hL : AuxNs2638) (hP : auxDef_126) (X : Frame Ω F) {f : F}
    (hf : f ∈ X.R (-1) 0) : lift hP X (0, f) ∈ derivationSubmoduleDef_6 (Ω := Ω) (F := F) hL := by
  set e : Derivation ℤ F F := f • X.D.restrictScalars ℤ with h_step_49467
  have he : AuxNs1031 (0 : Derivation ℤ Ω Ω) e := fun c => by simp [e]
  have hex : e X.x = f := by simp [e, X.hD]
  have h := eq_of_derivation_lem_714 hP X he
  rw [hex] at h
  rw [← h]
  intro Q
  have hz := Q.aux_eq_lem_12895 hL.fld_1474
  obtain ⟨-, hK⟩ := X.aux_ne_zero_lem_1183 hL.fld_124 hL.aux_sym_4124 hL.fld_949 hL.fld_1197 Q hz
  have h_step_34161 := (hL.aux_sym_3971 Ω F _ f).mp hf Q
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul, neg_one_mul, neg_neg, hK] at h_step_34161
  have h2 := Q.aux_sym_1014 hL.aux_sym_7194 h_step_34161 (Or.inr le_rfl : Q.aux_decl_218 (Q.aux_sym_61 (X.D Q.aux_sym_350)) (X.D Q.aux_sym_350))
  simpa [e] using h2

theorem finrank_linear_map_le_lem_4 (hL : AuxNs2638) (hP : auxDef_126) (X : Frame Ω F)
    [Module.Finite Ω (derivationSubmoduleComplexDef Ω)] [Module.Finite Ω (aux_sym_1882 hL hP X)]
    (θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω)
    (hθ : ∀ d, θ d = 0 ↔ ∃ a, AuxNs1031 d a ∧ ∀ P : aux_sym_9762 Ω F, P.aux_decl_218 0 (a P.aux_sym_350)) :
    Module.finrank Ω (LinearMap.ker (θ.domRestrict (derivationSubmoduleComplexDef Ω))) +
      Module.finrank Ω (X.R (-1) 0) ≤ Module.finrank Ω (aux_sym_1882 hL hP X) := by
  set fs : aux_sym_1882 hL hP X →ₗ[Ω] derivationSubmoduleComplexDef Ω :=
    (LinearMap.fst Ω (derivationSubmoduleComplexDef Ω) F).comp (aux_sym_1882 hL hP X).subtype with aux_sym_6822
  have hrn := LinearMap.finrank_range_add_finrank_ker fs
  have h1 : LinearMap.ker (θ.domRestrict (derivationSubmoduleComplexDef Ω)) ≤ LinearMap.range fs := by
    intro d hd
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hd
    obtain ⟨a, ha, hreg⟩ := (hθ d).mp hd
    refine ⟨⟨(d, a X.x), ?_⟩, rfl⟩
    rw [aux_lem_14466, ← eq_of_derivation_lem_714 hP X ha]
    exact hreg
  set j : X.R (-1) 0 →ₗ[Ω] aux_sym_1882 hL hP X :=
    ((LinearMap.inr Ω (derivationSubmoduleComplexDef Ω) F).comp (X.R (-1) 0).subtype).codRestrict (aux_sym_1882 hL hP X)
      (fun f => aux_mem_lem_1254 hL hP X f.2) with hj
  have h_step_14177 : Function.Injective j := by
    intro f f' h
    have := congrArg (fun p : aux_sym_1882 hL hP X => p.1.2) h
    exact Subtype.ext this
  have h2 : LinearMap.range j ≤ LinearMap.ker fs := by
    rintro _ ⟨f, rfl⟩
    rfl
  have h3 := Submodule.finrank_mono h1
  have h4 := Submodule.finrank_mono h2
  rw [LinearMap.finrank_range_of_inj h_step_14177] at h4
  omega

theorem finrank_le_of_intermediate_field_coprime_lem (hL : AuxNs2638) (hP : auxDef_126) (hD : auxDef_10453) (X : Frame Ω F)
    {m n : ℕ} {c : ℕ × ℕ → Ω} {x y : F} {P : aux_sym_9762 Ω F} (hX : X.x = x)
    (aux_sym_7039 : AuxNs3650 F m n c x y P) (hmn : m.Coprime n) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hgm : 2 * aux_sym_2928 Ω F ≤ m) (hgn : 2 * aux_sym_2928 Ω F ≤ n)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (c '' aux_sym_277 m n)) Ω) :
    Module.Finite Ω (aux_sym_1882 hL hP X) ∧
      Module.finrank Ω (aux_sym_1882 hL hP X) + 2 * aux_sym_2928 Ω F ≤ m + n + 3 := by
  have hxm := aux_sym_7039.pole.1
  have h_step_16070 := aux_sym_7039.pole.2
  have hx0 : x ≠ 0 := fun h => by rw [h, P.aux_sym_210] at hxm; omega
  have hy0 : y ≠ 0 := fun h => by rw [h, P.aux_sym_210] at h_step_16070; omega
  have aux_sym_1276 : ∀ (Q : aux_sym_9762 Ω F) (k : ℕ), Q.aux_decl_218 0 (k : F) := fun Q k => by
    simpa using Q.aux_sym_1816 hL.fld_124 (k : Ω)
  set L1 := aux_sym_2217 Ω (Finsupp.single P ((m + 1 : ℕ) : ℤ)) with aux_sym_9303
  set L2 := aux_sym_2217 Ω (Finsupp.single P ((n + 1 : ℕ) : ℤ)) with hL2
  set aux_sym_6390 := aux_sym_2217 Ω (Finsupp.single P ((m + n : ℕ) : ℤ)) with aux_sym_7299
  have hmem : ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), AuxNs1031 d a → a ∈ derivationSubmoduleDef_6 (Ω := Ω) (F := F) hL →
      a x ∈ L1 ∧ a y ∈ L2 ∧ (n : F) * y * a x - (m : F) * x * a y ∈ aux_sym_6390 := by
    intro d a hl hreg
    refine ⟨(hL.aux_sym_3971 Ω F _ _).mpr fun Q => ?_, (hL.aux_sym_3971 Ω F _ _).mpr fun Q => ?_,
      (hL.aux_sym_3971 Ω F _ _).mpr fun Q => ?_⟩ <;> by_cases hQ : Q = P
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.aux_lem_27824 (by push_cast; omega) (aux_lem_13935 hL hl Q (hreg Q) hx0 hxm)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact of_derivation_lem_201 hL hl Q (hreg Q) (aux_sym_7039.reg Q hQ).1
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.aux_lem_27824 (by push_cast; omega) (aux_lem_13935 hL hl Q (hreg Q) hy0 h_step_16070)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact of_derivation_lem_201 hL hl Q (hreg Q) (aux_sym_7039.reg Q hQ).2
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.aux_lem_27824 (by push_cast; omega) (of_derivation_lem_10 hL hl Q (hreg Q) hx0 hy0 hxm h_step_16070)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      have hxQ := (aux_sym_7039.reg Q hQ).1
      have h_step_49566 := (aux_sym_7039.reg Q hQ).2
      have h1 := Q.aux_sym_1014 hL.aux_sym_7194 (Q.aux_sym_1014 hL.aux_sym_7194 (aux_sym_1276 Q n) h_step_49566)
        (of_derivation_lem_201 hL hl Q (hreg Q) hxQ)
      have h2 := Q.aux_sym_1014 hL.aux_sym_7194 (Q.aux_sym_1014 hL.aux_sym_7194 (aux_sym_1276 Q m) hxQ)
        (of_derivation_lem_201 hL hl Q (hreg Q) h_step_49566)
      simp only [add_zero] at h1 h2
      exact Q.aux_sym_3675 hL.aux_sym_7194 hL.aux_sym_3120 h1 h2
  let h_step_27931 : Derivation ℤ F F →ₗ[Ω] F :=
    { toFun := fun a => a y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let h_step_18000 : aux_sym_1882 hL hP X →ₗ[Ω] F × F :=
    LinearMap.prod ((LinearMap.snd Ω (derivationSubmoduleComplexDef Ω) F).comp (aux_sym_1882 hL hP X).subtype)
      (h_step_27931.comp ((auxDef_12316 hP X).comp (((derivationSubmoduleComplexDef Ω).subtype.prodMap LinearMap.id).comp
        (aux_sym_1882 hL hP X).subtype)))
  have h_step_20187 : ∀ p : aux_sym_1882 hL hP X, h_step_18000 p = (p.1.2, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) y) :=
    fun p => rfl
  have hx : ∀ p : aux_sym_1882 hL hP X, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) x = p.1.2 :=
    fun p => hX ▸ (eq_of_derivation_lem_3 hP X _).2
  have aux_sym_7472 : ∀ p : aux_sym_1882 hL hP X, h_step_18000 p ∈ L1.prod L2 := by
    intro p
    rw [h_step_20187, Submodule.mem_prod]
    obtain ⟨h1, h2, -⟩ := hmem _ _ (eq_of_derivation_lem_3 hP X _).1 ((aux_lem_14466 hL hP X p.1).mp p.2)
    exact ⟨hx p ▸ h1, h2⟩
  let Ψ := h_step_18000.codRestrict (L1.prod L2) aux_sym_7472
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hp' : h_step_18000 p = 0 := congrArg Subtype.val hp
    rw [h_step_20187, Prod.mk_eq_zero] at hp'
    obtain ⟨aux_sym_706, hay⟩ := hp'
    set a := lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)
    have hax : a x = 0 := (hx p).trans aux_sym_706
    have hsum := alg_hom_sum_eq_zero_of_derivation_lem (eq_of_derivation_lem_3 hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)).1 aux_sym_7039.eq hax hay
    have hc := eq_zero_of_alg_hom_coprime_lem hL P hx0 hy0 hmn hxm h_step_16070 _ hsum
    have aux_sym_6653 := aux_eq_zero_lem_3 hD _ halg _ p.1.1.2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact hc q hq)
    exact Subtype.ext (Prod.ext (Subtype.ext aux_sym_6653) aux_sym_706)
  have h_step_10082 : Module.Finite Ω L1 := hL.fld_1753 Ω F _
  have h_step_37835 : Module.Finite Ω L2 := hL.fld_1753 Ω F _
  have h_step_35503 : Module.Finite Ω (L1.prod L2) := Module.Finite.equiv (Submodule.prodEquiv L1 L2).symm
  have h_step_2547 : Module.Finite Ω (aux_sym_1882 hL hP X) := Module.Finite.of_injective Ψ hinj
  refine ⟨h_step_2547, ?_⟩
  obtain ⟨u, hu, hu'⟩ := aux_lem_24872 hL P (N := m) (by omega)
  have aux_sym_8036 : LinearMap.range Ψ ≠ ⊤ := by
    intro htop
    have h_step_34728 : (⟨(u, 0), Submodule.mem_prod.mpr ⟨hu, L2.zero_mem⟩⟩ : L1.prod L2) ∈
        LinearMap.range Ψ := htop ▸ Submodule.mem_top
    obtain ⟨p, hp⟩ := h_step_34728
    have hp' : h_step_18000 p = (u, 0) := congrArg Subtype.val hp
    rw [h_step_20187, Prod.mk.injEq] at hp'
    obtain ⟨hf, hay⟩ := hp'
    obtain ⟨-, -, h3⟩ := hmem _ _ (eq_of_derivation_lem_3 hP X _).1 ((aux_lem_14466 hL hP X p.1).mp p.2)
    rw [hay, hx p, hf, mul_zero, sub_zero] at h3
    have h_step_25751 := (hL.aux_sym_3971 Ω F _ _).mp h3 P
    rw [Finsupp.single_eq_same] at h_step_25751
    have hu0 : u ≠ 0 := fun h => hu' (Or.inl h)
    have aux_sym_1189 : P.aux_sym_61 u < -m := by
      by_contra h
      exact hu' (Or.inr (by omega))
    have hcz : CharZero Ω := (inferInstance : AuxNs699 Ω F).fld_2218
    have aux_sym_1930 : (n : Ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have aux_sym_8200 : (n : F) * y * u = algebraMap Ω F (n : Ω) * (y * u) := by
      rw [map_natCast, mul_assoc]
    rw [aux_sym_8200] at h_step_25751
    rcases h_step_25751 with h | h
    · rw [← aux_sym_8200] at h
      simp [hy0, hu0, show (n : F) ≠ 0 from by
        rw [← map_natCast (algebraMap Ω F)]; exact (map_ne_zero _).mpr aux_sym_1930] at h
    · rw [P.alg_hom_eq_lem_51 hL.aux_sym_7194 hL.fld_124 aux_sym_1930, hL.aux_sym_7194 Ω F P y u hy0 hu0, h_step_16070] at h
      push_cast at h
      omega
  have hlt := Submodule.finrank_lt aux_sym_8036
  rw [LinearMap.finrank_range_of_inj hinj, (Submodule.prodEquiv L1 L2).finrank_eq,
    Module.finrank_prod] at hlt
  have hr1 : (Module.finrank Ω L1 : ℤ) = (m + 1 : ℕ) + 1 - aux_sym_2928 Ω F :=
    finrank_finsupp_eq_lem hL P (by push_cast; omega)
  have aux_sym_4352 : (Module.finrank Ω L2 : ℤ) = (n + 1 : ℕ) + 1 - aux_sym_2928 Ω F :=
    finrank_finsupp_eq_lem hL P (by push_cast; omega)
  omega

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5362
