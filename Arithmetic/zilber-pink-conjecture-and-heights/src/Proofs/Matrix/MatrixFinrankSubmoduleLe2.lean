import Proofs.Matrix.MatrixSubmodulePrimeDefs
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEq13
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_8820
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_6671.LT.A Module Submodule
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {L : MatrixSumStruct n} {Z Z' Z'' : aux_sym_5898 n} {W : Submodule ℂ (aux_sym_3583 n ℂ)}
theorem aux_le_lem_2915 (h : ∀ a ∈ Z, aux_sym_135 (aux_sym_8218 a) ∈ W) : aux_sym_13 Z ≤ W := span_le.2 (by
  rintro _ ⟨a, m, rfl⟩
  exact (congrArg (· ∈ W) (funext fun i => Complex.ofReal_ratCast (a i))).mp (h a m))
theorem aux_iff_lem_243 {a : aux_sym_3583 n ℚ} : aux_sym_135 (aux_sym_8218 a) ∈ aux_sym_13 Z ↔ a ∈ Z := aux_lem_1289.trans aux_iff_lem_1369
theorem aux_eq_lem_2748 (a b : aux_sym_3583 n ℚ) : aux_sym_135 (aux_sym_8218 (ad L ℚ a *ᵥ b)) = B L (aux_sym_135 (aux_sym_8218 a)) (aux_sym_135 (aux_sym_8218 b)) := by rw [← aux_eq_lem_7051, aux_eq_lem_7569]
theorem aux_sym_10948 (h : ∀ a ∈ Z, ∀ b ∈ Z', ad L ℚ a *ᵥ b ∈ Z'') : ∀ a ∈ aux_sym_13 Z, ∀ b ∈ aux_sym_13 Z', B L a b ∈ aux_sym_13 Z'' := fun _ m =>
  aux_iff_lem_929.1 (aux_le_lem_2915 (W := aux_sym_79 L (aux_sym_13 Z') (aux_sym_13 Z'')) (fun a u => aux_iff_lem_929.2 fun _ v => aux_le_lem_2915 (W := (aux_sym_13 Z'').comap (B L _))
    (fun b w => show B L _ _ ∈ _ from aux_eq_lem_2748 (L := L) a b ▸ aux_iff_lem_243.2 (h a u b w)) v) m)
theorem finrank_complex_eq_lem_21 : finrank ℂ (aux_sym_13 Z) = finrank ℚ Z := by
  have b := finBasis ℚ Z
  have i : LinearIndependent ℂ fun k => algebraMap ℚ ℂ ∘ (b k).1 :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' Z.subtype Z.ker_subtype)
  rw [show aux_sym_13 Z = span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1) from le_antisymm (span_le.2 ?_)
    (span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, (b k).2, rfl⟩)), finrank_span_eq_card i, Fintype.card_fin]
  rintro _ ⟨a, m, rfl⟩
  exact (b.span_eq.ge.trans ((span_le (p := ((span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1)).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℂ).compLeft _ ∘ₗ Z.subtype))).2 (by rintro _ ⟨k, rfl⟩; exact subset_span ⟨k, rfl⟩))) (mem_top (x := ⟨a, m⟩))
section
variable {H : AuxNs4060 n l} {s op m ν h} (r : AuxNs6463 H s op m ν h)
variable (s op h) in
def aux_sym_425 : s ⊕ s ⊕ s → aux_sym_3583 n ℂ := Sum.elim (h ·) (Sum.elim (aux_sym_8738 ·) (aux_sym_8738 <| op ·))
theorem aux_le_lem_6490 (k : ∀ i, aux_sym_425 s op h i ∈ W) : span ℂ (Set.range (aux_sym_425 s op h)) ≤ W := span_le.2 (Set.range_subset_iff.2 k)
theorem aux_sym_9351 {x y} (e : x = y) (m : y ∈ W) : x ∈ W := e ▸ m
theorem aux_eq_lem_10840 (σ : aux_sym_5908) (a : Fin n) : S σ (aux_sym_8738 a) = aux_sym_8738 a :=
  funext fun i => (Pi.apply_single (fun _ => σ) (fun _ => map_zero σ) _ _ _).trans (by rw [map_one])
theorem aux_eq_zero_lem_770 {a o} (e : H.wt a ≠ 0) : aux_decl_274 H o (aux_sym_8738 a) = 0 := by
  rw [aux_lem_31898, aux_sym_7816]
  exact Int.cast_eq_zero.2 (by_contra fun z => e (add_eq_right.1 (H.aux_sym_8744 _ _ _ z).symm))
include r
theorem AuxNs6463.aux_sym_294 : LinearIndependent ℂ (aux_sym_425 s op h) := by
  have c := fun o : s => r.aux_sym_3150 o (r.aux_sym_638 o o.2)
  have d : ∀ o o' : s, op o ≠ o' := fun o o' e => by
    have := e ▸ (c o).aux_sym_4350
    by_cases f : o'.1 = o
    · rw [f, (c o).two] at this; omega
    · rw [r.aux_decl_262 o'.2 o.2 f] at this; omega
  refine .of_pairwise_dual_eq_zero_one _ (Sum.elim ((2 : ℂ)⁻¹ • aux_decl_274 H ·) (Sum.elim (fun o => .proj o.1) fun o => .proj (op o))) ?_ ?_
  · rintro (o | o | o) (o' | o' | o') e
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (((r.co _).2 _).trans (Int.cast_eq_zero.2 (r.aux_decl_262 o.2 o'.2 fun f => e (by rw [Subtype.ext f]))))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (aux_eq_zero_lem_770 (r.aux_sym_638 _ o'.2))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (aux_eq_zero_lem_770 (c o').aux_lem_193)
    · exact (r.co _).1 _ (r.aux_sym_638 _ o.2)
    · exact Pi.single_eq_of_ne (fun f => e (by rw [Subtype.ext f])) _
    · exact Pi.single_eq_of_ne (d o' o).symm _
    · exact (r.co _).1 _ (c o).aux_lem_193
    · exact Pi.single_eq_of_ne (d o o') _
    · exact Pi.single_eq_of_ne (fun f => e (by
        rw [Subtype.ext (H.one _ _ (add_right_cancel ((f ▸ (c o).aux_sym_2786).trans (c o').aux_sym_2786.symm)) (r.aux_sym_638 _ o.2))])) _
  · rintro (o | o | o)
    · exact (congrArg ((2 : ℂ)⁻¹ * ·) ((r.co _).2 _)).trans (by rw [(c o).two]; norm_num)
    all_goals exact Pi.single_eq_same _ _
theorem AuxNs6463.aux_sym_9307 {x} (u : x ∈ aux_sym_8497 H) : ∀ y ∈ span ℂ (Set.range (aux_sym_425 s op h)), B H.L x y ∈ span ℂ (Set.range (aux_sym_425 s op h)) :=
  fun _ v => mem_comap.1 (aux_le_lem_6490 (by
    rintro (o | o | o)
    · exact mem_comap.2 (aux_sym_9351 (aux_eq_zero_lem_194 r.σ u (r.co _).1) (zero_mem _))
    · exact mem_comap.2 (aux_sym_9351 (aux_eq_lem_7534 u _) (smul_mem _ _ (subset_span ⟨.inr (.inl o), rfl⟩)))
    · exact mem_comap.2 (aux_sym_9351 (aux_eq_lem_7534 u _) (smul_mem _ _ (subset_span ⟨.inr (.inr o), rfl⟩)))) v)
theorem AuxNs6463.aux_sym_60 : Lie.Sub H.L (span ℂ (Set.range (aux_sym_425 s op h))) := fun _ u => aux_iff_lem_929.1 (aux_le_lem_6490 (by
  have k : ∀ (o : s) (a : Fin n), a = o ∨ a = op o → aux_sym_8738 a ∈ span ℂ (Set.range (aux_sym_425 s op h)) →
      aux_sym_8738 a ∈ aux_sym_79 H.L (span ℂ (Set.range (aux_sym_425 s op h))) (span ℂ (Set.range (aux_sym_425 s op h))) := fun o a e v =>
    aux_iff_lem_929.2 fun _ w => mem_comap.1 (aux_le_lem_6490 (by
      have g := smul_mem _ ((m o : ℂ) / 2) (subset_span (R := ℂ) (s := Set.range (aux_sym_425 s op h)) ⟨.inl o, rfl⟩)
      have z : ∀ {y}, y = 0 → y ∈ span ℂ (Set.range (aux_sym_425 s op h)) := fun y => y ▸ zero_mem _
      rintro (o' | o' | o')
      · exact (congrArg (· ∈ _) (aux_sym_144 _ _)).mpr (neg_mem (r.aux_sym_9307 (r.co _).1 _ v))
      all_goals
        by_cases f : o.1 = o'
        swap
        · first | exact z (r.aux_sym_3657 o.2 o'.2 f e).2.1 | exact z (r.aux_sym_3657 o.2 o'.2 f e).2.2
        obtain rfl := Subtype.ext f
        rcases e with rfl | rfl <;> first
          | exact z (aux_lem_12035 _)
          | exact (congrArg (· ∈ _) (r.aux_sym_2110 o.2)).mpr g
          | exact (congrArg (· ∈ _) ((aux_sym_144 _ _).trans (congrArg (-·) (r.aux_sym_2110 o.2)))).mpr (neg_mem g)) w)
  rintro (o | o | o)
  exacts [aux_iff_lem_929.2 (r.aux_sym_9307 (r.co _).1), k o _ (.inl rfl) (subset_span ⟨.inr (.inl o), rfl⟩),
    k o _ (.inr rfl) (subset_span ⟨.inr (.inr o), rfl⟩)]) u)
theorem AuxNs6463.aux_sym_332 : finrank ℂ (span ℂ (Set.range (aux_sym_425 s op h))) = 3 * finrank ℂ ↥(span ℂ (Set.range (aux_sym_425 s op h)) ⊓ aux_sym_8497 H) := by
  obtain ⟨π, p1, p0⟩ : ∃ π : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ, (∀ x ∈ aux_sym_8497 H, π x = x) ∧ ∀ a, H.wt a ≠ 0 → π (aux_sym_8738 a) = 0 :=
    ⟨(diagonal fun i => if H.wt i = 0 then (1 : ℂ) else 0).mulVecLin, fun x u => funext fun i => by
      rw [mulVecLin_apply, mulVec_diagonal]
      split_ifs with e
      exacts [one_mul _, (zero_mul _).trans (u i e).symm], fun a e => by
      rw [mulVecLin_apply, diagonal_mulVec_single, if_neg e, zero_mul, Pi.single_zero]⟩
  rw [show span ℂ (Set.range (aux_sym_425 s op h)) ⊓ aux_sym_8497 H = span ℂ (Set.range (aux_sym_425 s op h ∘ .inl)) from le_antisymm
    (fun x u => (congrArg (· ∈ _) (p1 x (mem_inf.1 u).2)).mp (mem_comap.1 (aux_le_lem_6490 ?_ (mem_inf.1 u).1))) (span_le.2 (by
      rintro _ ⟨o, rfl⟩; exact ⟨subset_span ⟨_, rfl⟩, (r.co _).1⟩)), finrank_span_eq_card r.aux_sym_294,
    finrank_span_eq_card (r.aux_sym_294.comp _ Sum.inl_injective), Fintype.card_sum, Fintype.card_sum]
  · omega
  rintro (o | o | o)
  · exact mem_comap.2 (aux_sym_9351 (p1 _ (r.co _).1) (subset_span ⟨o, rfl⟩))
  · exact mem_comap.2 (aux_sym_9351 (p0 _ (r.aux_sym_638 _ o.2)) (zero_mem _))
  · exact mem_comap.2 (aux_sym_9351 (p0 _ (r.aux_sym_3150 _ (r.aux_sym_638 _ o.2)).aux_lem_193) (zero_mem _))
end
theorem aux_lem_7153 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) : submoduleComplexDef_28 := fun D 𝔱 l H P s op m ν h h_step_41578 M r w aux_sym_6833 aux_sym_6407 => by
  have u := (isUnit_iff_isUnit_det _).1 M.un
  have pi : ∀ x, P *ᵥ P⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have inj : Function.Injective P.mulVecLin := mulVec_injective_iff_isUnit.2 M.un
  have aux_sym_1028 : ∀ x y, B D.L (P *ᵥ x) (P *ᵥ y) = P *ᵥ B H.L x y := fun x y => by rw [complex_eq_lem_416, complex_eq_lem_416, mulVec_mulVec, mulVec_mulVec, M.hm]
  have sg : ∀ (σ : aux_sym_5908) a, (P⁻¹ * P.map σ) a h_step_41578 ≠ 0 → S σ (P *ᵥ aux_sym_8738 h_step_41578) = (P⁻¹ * P.map σ) a h_step_41578 • P *ᵥ aux_sym_8738 a := fun σ a e => by
    rw [← mulVec_smul, ← (M.sj σ).aux_sym_139 e ((M.sj σ).aux_ne_zero_lem_383 e w), ← mulVec_mulVec, pi, eq_of_matrix_complex_lem_243, aux_eq_lem_10840]
  obtain ⟨V, hV⟩ : ∃ V, V = (span ℂ (Set.range (aux_sym_425 s op h))).map P.mulVecLin := ⟨_, rfl⟩
  have sub : Lie.Sub D.L V := by
    rw [hV]
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, r.aux_sym_60 x a y b, (aux_sym_1028 x y).symm⟩
  have aux_sym_9307 : ∀ x ∈ aux_sym_13 𝔱, ∀ y ∈ V, B D.L x y ∈ V := fun x a => by
    rw [hV, ← pi x]
    rintro _ ⟨y, b, rfl⟩
    exact ⟨_, r.aux_sym_9307 ((M.aux_sym_1814 _).1 ((pi x).symm ▸ a)) y b, (aux_sym_1028 _ y).symm⟩
  have v0 : P *ᵥ aux_sym_8738 h_step_41578 ≠ 0 := fun z => aux_sym_6833 (by rw [z, map_zero])
  have mem : ∀ σ, S σ (P *ᵥ aux_sym_8738 h_step_41578) ∈ V := fun σ => by
    obtain ⟨a, e⟩ : ∃ a, (P⁻¹ * P.map σ) a h_step_41578 ≠ 0 := by
      by_contra! z
      refine aux_ne_zero_lem_852 (σ := σ) v0 ?_
      rw [eq_of_matrix_complex_lem_243, aux_eq_lem_10840, ← pi (_ *ᵥ _), mulVec_mulVec _ P⁻¹, mulVec_single_one, show (P⁻¹ * P.map σ).col h_step_41578 = 0 from funext z, mulVec_zero]
    rw [sg σ a e, hV]
    obtain ⟨o, k, rfl | rfl⟩ := (aux_sym_6407 a).2 ⟨σ, e⟩
    exacts [smul_mem _ _ ⟨_, subset_span ⟨.inr (.inl ⟨_, k⟩), rfl⟩, rfl⟩, smul_mem _ _ ⟨_, subset_span ⟨.inr (.inr ⟨_, k⟩), rfl⟩, rfl⟩]
  have min : ∀ W, Lie.Sub D.L W → (∀ σ, S σ (P *ᵥ aux_sym_8738 h_step_41578) ∈ W) → V ≤ W := fun W a b => by
    have k : ∀ o ∈ s, ∀ c, c = o ∨ c = op o → P *ᵥ aux_sym_8738 c ∈ W := fun o i c e =>
      let ⟨σ, f⟩ := (aux_sym_6407 c).1 ⟨o, i, e⟩; (W.smul_mem_iff f).1 (sg σ c f ▸ b σ)
    rw [hV, map_le_iff_le_comap, span_le]
    rintro _ ⟨o | o | o, rfl⟩
    · refine (W.smul_mem_iff (r.aux_lem_419 o.2)).1 ((congrArg (· ∈ W) ?_).mp (a _ (k _ o.2 _ (.inl rfl)) _ (k _ o.2 _ (.inr rfl))))
      exact (aux_sym_1028 _ _).trans (by rw [r.aux_sym_2110 o.2, mulVec_smul]; rfl)
    exacts [k _ o.2 _ (.inl rfl), k _ o.2 _ (.inr rfl)]
  obtain ⟨T, hT⟩ := aux_sym_6495 a2 fun σ => min (V.comap (S σ)) (comap_lem_10 sub σ) fun ρ => mem (ρ.trans σ)
  have aux_sym_3129 : aux_sym_135 D.y₀ ∈ aux_sym_13 𝔱 := aux_lem_1289.2 M.aux_sym_7269.1.2.2
  have le : ∀ Z, D.Sub Z → P *ᵥ aux_sym_8738 h_step_41578 ∈ aux_sym_13 Z → T ≤ Z := fun Z a b x c =>
    aux_iff_lem_243.1 (min _ (aux_sym_10948 a) (fun σ => aux_mem_lem_754 σ _ b) (hT ▸ aux_iff_lem_243.2 c))
  have im : ∀ Z (W : Submodule ℂ _), P *ᵥ aux_sym_8738 h_step_41578 ∈ aux_sym_13 Z → (∀ x ∈ Z, aux_sym_135 (ad D.L ℝ D.y₀ *ᵥ aux_sym_8218 x) ∈ W) → P *ᵥ aux_sym_8738 h_step_41578 ∈ W := fun Z W a b => by
    have c : B D.L (aux_sym_135 D.y₀) (P *ᵥ aux_sym_8738 h_step_41578) ∈ W := aux_le_lem_2915 (W := W.comap (B D.L _)) (fun x i => show B D.L _ _ ∈ W from aux_eq_lem_7569 (L := D.L) _ _ ▸ b x i) a
    rw [← pi (aux_sym_135 D.y₀), aux_sym_1028, aux_eq_lem_7534 ((M.aux_sym_1814 _).1 ((pi _).symm ▸ aux_sym_3129)), mulVec_smul] at c aux_sym_6833
    exact (W.smul_mem_iff (left_ne_zero_of_smul aux_sym_6833)).1 c
  have n1 : ∀ x ∈ T, ad D.L ℝ D.y₀ *ᵥ aux_sym_8218 x ∈ aux_sym_4713 T := fun x a => aux_lem_1289.1 (by rw [aux_eq_lem_7569, hT]; exact aux_sym_9307 _ aux_sym_3129 _ (hT ▸ aux_iff_lem_243.2 a))
  refine ⟨T, ⟨⟨⟨M.aux_sym_7269.1.1, fun x a y b => aux_iff_lem_243.1 (by rw [aux_eq_lem_2748, hT]; exact sub _ (hT ▸ aux_iff_lem_243.2 a) _ (hT ▸ aux_iff_lem_243.2 b)), n1⟩,
    fun Z a b => le Z a (im T _ (hT ▸ mem (.refl ℂ)) fun x i => aux_lem_1289.2 (b ⟨n1 x i, _, rfl⟩))⟩,
    fun x a y b => aux_iff_lem_243.1 (by rw [aux_eq_lem_2748, hT]; exact aux_sym_9307 _ (aux_iff_lem_243.2 a) _ (hT ▸ aux_iff_lem_243.2 b)), ?_, ?_⟩, ?_⟩
  · rw [← finrank_complex_eq_lem_21, ← finrank_complex_eq_lem_21, aux_eq_lem_4102, hT, show aux_sym_13 𝔱 = (aux_sym_8497 H).map P.mulVecLin from Submodule.ext fun x =>
      ⟨fun a => ⟨_, (M.aux_sym_1814 _).1 ((pi x).symm ▸ a), pi x⟩, fun ⟨y, a, b⟩ => b ▸ (M.aux_sym_1814 y).2 a⟩, hV, ← Submodule.map_inf _ inj,
      ← (equivMapOfInjective _ inj _).finrank_eq, ← (equivMapOfInjective _ inj _).finrank_eq, r.aux_sym_332]
  · obtain ⟨Z, z, y, a, b⟩ : ∃ Z, AuxNs6498.finrankDef_2 D.y₀ 𝔱 Z ∧ ∃ y ∈ aux_sym_4713 Z, (P⁻¹ *ᵥ aux_sym_135 y) h_step_41578 ≠ 0 := by
      by_contra! z
      have := im ⊤ (LinearMap.ker (LinearMap.proj h_step_41578 ∘ₗ P⁻¹.mulVecLin)) (aux_lem_3956.2 fun _ => trivial) fun x _ =>
        M.aux_sym_7269.2.2.trans (iSup₂_le (a := ((LinearMap.ker (LinearMap.proj h_step_41578 ∘ₗ P⁻¹.mulVecLin)).restrictScalars ℝ).comap
          ((Algebra.linearMap ℝ ℂ).compLeft _)) z) ⟨_, rfl⟩
      replace this : (P⁻¹ *ᵥ P *ᵥ aux_sym_8738 h_step_41578) h_step_41578 = 0 := this
      rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
      simp at this
    exact fun x c => z.2.2.2 x (le Z z.1.1.2.1 (mem_of_submodule_complex_lem_3 M.σ (W := (aux_sym_13 Z).comap P.mulVecLin) (fun g i v j =>
      show P *ᵥ _ ∈ aux_sym_13 Z from aux_sym_1028 g v ▸ aux_sym_10948 z.2.1 _ ((M.aux_sym_1814 g).2 i) _ j) (show P *ᵥ _ ∈ aux_sym_13 Z from (pi _).symm ▸ aux_lem_1289.2 a) b w) c)
  rw [hT, hV, map_span]
  refine congrArg _ (Set.ext fun v => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨o | o | o, rfl⟩, rfl⟩
    exacts [⟨_, o.2, .inl rfl⟩, ⟨_, o.2, .inr (.inl rfl)⟩, ⟨_, o.2, .inr (.inr rfl)⟩]
  · rintro ⟨o, k, rfl | rfl | rfl⟩
    exacts [⟨_, ⟨.inl ⟨o, k⟩, rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inl ⟨o, k⟩), rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inr ⟨o, k⟩), rfl⟩, rfl⟩]

end aux_sym_6671.aux_sym_6390.aux_sym_8820
