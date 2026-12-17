import Proofs.NumberField.NumberFieldMvpolyMatrix128
import Proofs.Matrix.MatrixDetSubmoduleExists2

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.E
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671 aux_sym_4729.K aux_sym_4729.AuxNs924 Set
open AuxNs1671.S hiding eq_zero_of_submodule_linear_map_lem_3 aux_sym_7951
open aux_sym_4729 (aux_sym_6058 A aux_sym_1701 auxDef_6426 AuxStruct114 aux_sym_8270 aux_sym_2788 AuxNs4330)
open aux_sym_9078 (AuxNs382)
open aux_sym_2832 (aux_sym_241 auxDef_11792 auxDef_13014 auxDef_11251 aux_sym_10858)
variable {n m g r i j a b R : ℕ} {D : aux_sym_2482 n} {F : ℕ → ℕ}

theorem aux_sym_240 (l : AuxNs382) (M : auxDef_11792) (aux_sym_7414 : auxDef_13014) (aux_sym_9823 : auxDef_11251) {y₀ v₀ s₀} (h : AuxNs94 D y₀) (aux_sym_6589 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) {L' : MatrixSumStruct m} {α β}
    (A : AuxStruct17 D L' α β) (k : aux_sym_9860 D g r) (S : AuxNs163 D k.χ) (p : ∀ j, AuxNs1671.S.aux_sym_7951 D y₀ (aux_decl_221 ℝ (k.χ j))) {aux_sym_9779 E ρ π e sg pr μ₀}
    (o : aux_sym_94 D μ₀ = aux_sym_94 D (aux_sym_6220 D y₀ v₀ s₀)) : ∃ ε : AuxNs79 D μ₀ r ⟨⟨m, L', _, A.aux_sym_8060 h⟩, aux_sym_9779, E, ρ, π, e, sg, pr⟩ (D.u.map (k.s ℚ)),
      ε.ρ = k.ρ ℚ M ∧ ε.α = α := by
  have c : ∀ x i j, k.ρ ℚ M x (aux_sym_2832.aux_sym_7858 g r (.inl i)) (aux_sym_2832.aux_sym_7858 g r (.inr (.inr j))) = (aux_sym_3042 ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [aux_sym_9860.ρ, aux_sym_9860.ρ₀, aux_sym_241, aux_sym_2832.aux_sym_7739, aux_sym_9860.v]
  have c' : ∀ (v : Fin r → aux_sym_3583 n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (aux_sym_2832.aux_sym_7858 g r (.inl i)) (aux_sym_2832.aux_sym_7858 g r (.inr (.inr j)))) =
      ∑ j, aux_sym_3042 ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ aux_sym_10858 g r ×ˢ aux_sym_6671.aux_sym_94 L' (aux_sym_3042 ℝ α *ᵥ y₀) ∧ aux_sym_135 x.2 = I • aux_sym_3042 ℂ α *ᵥ μ ∧ aux_sym_2832.aux_sym_8744 x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.aux_eq_lem_2228 M (aux_sym_9502 h) x⟩, ⟨A.aux_decl_128, k.inj S M A h, ?_, fun x q => (A.aux_sym_7989 (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.aux_sym_6514 u, (c' _).trans (k.aux_decl_369 u)⟩⟩, fun s q d i => ?_⟩, rfl, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.aux_sym_5470 M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.aux_sym_5470 M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.aux_lem_30172 (aux_sym_9502 h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (aux_sym_2832.aux_sym_237 g r), ← aux_eq_lem_7805 D.w, k.aux_eq_lem_7353, aux_sym_2832.aux_sym_237,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.aux_iff_lem_1398 M).2 ⟨(k.aux_eq_zero_lem_1731 (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [aux_lem_6188, q]; simp [aux_sym_8248]
    · simp [aux_eq_zero_lem_1977 aux_sym_6643, k.aux_sym_7481 S]
  · have := k.rel (μ := μ) S M A h l aux_sym_7414 aux_sym_9823 p aux_sym_6589 hs
    rw [o, show ∑ i, μ i • aux_sym_2832.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.sum_eq_lem_586 M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (aux_lem_13777 l M aux_sym_7414 aux_sym_9823 q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.aux_eq_lem_12591, aux_lem_15571 (a j), aux_lem_15571 (b j), -mulVec_mulVec] using
      congrArg (aux_sym_3042 ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (aux_sym_8228 q).2.2, (aux_eq_zero_lem_1977 (aux_decl_409 w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.aux_sym_5470 M q, aux_sym_241, aux_sym_2832.aux_sym_7739, aux_sym_9860.s, aux_sym_8228 q, aux_eq_lem_7805] using d (aux_sym_2832.aux_sym_7858 g r (.inr (.inl j))) (aux_sym_2832.aux_sym_7858 g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem aux_le_lem_3118 (g : AuxStruct114 F) (B : aux_sym_6058 R) (k : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j ((aux_sym_6872 g B).aux_sym_326 i) ≤ (aux_sym_6872 g B).aux_sym_326 k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  exact (aux_sym_4136 g (by omega) _).trans (Function.iterate_add_apply F m i R).ge
theorem aux_lem_25768 {K β : Type} [Field K] [aux_sym_4729.AuxNs165 K β] {x : β} (h : auxDef_6426 K a x) (l : a ≤ b) : auxDef_6426 K b x := fun j => aux_sym_8505 (h j) l
theorem aux_lem_33514 {σ τ : Type} {α : Matrix σ τ ℚ} (h : AuxNs4330 a α) (l : a ≤ b) : AuxNs4330 b α := fun i j => aux_sym_8505 (h i j) l
theorem aux_lem_8071 {L : MatrixSumStruct n} (h : aux_sym_4729.aux_sym_270 L a) (l : a ≤ b) : aux_sym_4729.aux_sym_270 L b := ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Nat.cast_le.2 l)⟩
theorem aux_lem_30134 {D : AuxStruct54} (h : aux_sym_2788 D a) (l : a ≤ b) : aux_sym_2788 D b := ⟨h.1.trans l, aux_lem_8071 h.2.1 l, aux_lem_25768 h.2.2 l⟩
theorem aux_lem_4814 {B : AuxNs6218 g} (h : aux_sym_8460 B a) (l : a ≤ b) : aux_sym_8460 B b := ⟨aux_lem_30134 h.1 l, aux_lem_30134 h.2.1 l, aux_lem_30134 h.2.2.1 l, fun i => aux_lem_33514 (h.2.2.2 i) l⟩
theorem aux_lem_11014 {x : aux_sym_3583 n ℚ} (h : aux_sym_4554 a x) (l : a ≤ b) : aux_sym_4554 b x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem aux_lem_25816 {x : aux_sym_3583 n ℚ} (h : aux_sym_4554 a x) : auxDef_6426 ℚ a x := fun i => aux_lem_24355 (h i.1).1 (h i.1).2
theorem aux_lem_16413 (h : aux_sym_270 D a) (l : a ≤ b) : aux_sym_270 D b := ⟨h.1.trans l, (aux_lem_8071 ⟨h.1, h.2.1⟩ l).2, aux_lem_11014 h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ q => ⟨q.1, aux_lem_11014 q.2 l⟩)⟩
theorem aux_lem_30955 {μ₀} {B : AuxNs6218 g} {𝔲} {e : AuxNs79 D μ₀ r B 𝔲} (h : aux_sym_4141 e a) (l : a ≤ b) : aux_sym_4141 e b :=
  ⟨aux_lem_16413 h.1 l, h.2.1.trans l, aux_lem_4814 h.2.2.1 l, aux_lem_33514 h.2.2.2.1 l, fun i => aux_lem_33514 (h.2.2.2.2.1 i) l, h.2.2.2.2.2.trans
    (Submodule.span_mono fun _ q => ⟨q.1, q.2.imp fun _ q => ⟨fun i j => (q.1 i j).trans (Nat.cast_le.2 l), q.2⟩⟩)⟩
theorem aux_sym_120 {s : Sc} (h : aux_sym_270 D a) (l : a ≤ s.R) : aux_sym_9112 s D.L 0 ∧ aux_sym_8737 ℚ s D.w 0 := ⟨⟨aux_lem_8071 ⟨h.1, h.2.1⟩ l⟩, ⟨aux_lem_25768 (aux_lem_25816 h.2.2.1) l⟩⟩

theorem aux_lem_8611 (x : AuxStruct182) (γ : AuxStruct114 F) (aux_sym_3129 : aux_sym_4729.aux_sym_3415 F) (aux_sym_7690 : auxDef_9637 F) : auxDef_9501 (aux_sym_8270 F) := by
  rintro n D _ ⟨y₀, v₀, s₀, h₀, aux_sym_6589, hs, rfl⟩ R B aux_sym_10448
  obtain ⟨s, e⟩ : ∃ s, s = aux_sym_6872 γ B := ⟨_, rfl⟩
  have st : ∀ {j i} k, j + 9 * i ≤ 9 * k → A j (s.aux_sym_326 i) ≤ s.aux_sym_326 k := fun k l => e ▸ aux_le_lem_3118 γ B k l
  have aux_sym_6786 : ∀ i, F (s.aux_sym_326 i) = s.aux_sym_326 (i + 1) := fun i => e ▸ ((aux_sym_6872 γ B).aux_decl_289 i).symm
  rw [show aux_sym_8270 F R = s.aux_sym_326 99 from e ▸ rfl]
  replace aux_sym_10448 : ∀ i, aux_sym_270 D (s.aux_sym_326 i) := fun i => aux_lem_16413 aux_sym_10448 (e ▸ (aux_sym_6872 γ B).up (i := 0))
  clear e
  have := fun i => (aux_sym_120 (s := aux_sym_10768 (s.aux_sym_8675 i)) (aux_sym_10448 i) le_rfl).1
  have := fun i => (aux_sym_120 (s := aux_sym_10768 (s.aux_sym_8675 i)) (aux_sym_10448 i) le_rfl).2
  obtain ⟨m, L', α, β, a, ⟨c1⟩, ⟨c2⟩⟩ := aux_exists_lem_582 (s := aux_sym_10768 (s.aux_sym_8675 0)) (D := D)
  replace c1 := aux_lem_8071 c1 (st 7 (by omega))
  replace c2 := aux_lem_25768 c2 (st 8 (by omega))
  obtain ⟨_, o, aux_sym_10146⟩ := aux_sym_3129 m L' _ (s.aux_sym_8675 7) c1 _ (a.aux_sym_8060 h₀)
  obtain ⟨y, q, rfl, -⟩ := a.aux_sym_1139 h₀ o
  have h := aux_sym_7783.aux_lem_276 q
  rw [aux_sym_6786] at aux_sym_10146
  have : aux_sym_8737 ℚ (aux_sym_10768 (s.aux_sym_8675 8)) α 0 := ⟨c2⟩
  have : aux_sym_8737 ℝ (aux_sym_10768 (s.aux_sym_8675 8)) (aux_sym_3042 ℝ α *ᵥ y) 0 := ⟨aux_sym_10146⟩
  have : aux_sym_8737 ℝ (aux_sym_10768 (s.aux_sym_8675 15)) y 0 := ⟨aux_lem_25768 (aux_sym_821 (s.aux_sym_8675 8) h a) (st 15 (by omega))⟩
  obtain ⟨r, aux_sym_1168, χ, p, S, aux_sym_10046⟩ := aux_lem_23380 (s.aux_sym_8675 15) h
  replace aux_sym_10046 := aux_lem_25768 aux_sym_10046 (st 20 (by omega))
  have : aux_sym_2733 s n 0 := ⟨(aux_sym_10448 0).1⟩
  have : aux_sym_2733 s r 1 := ⟨aux_sym_1168.trans (aux_sym_5 s _ _)⟩
  obtain ⟨_, _⟩ := aux_sym_120 (s := aux_decl_436 0 (s.aux_sym_8675 20)) (aux_sym_10448 20) le_rfl
  have : aux_sym_2733 (aux_decl_436 0 (s.aux_sym_8675 20)) r 0 := ⟨aux_sym_5 s _ 20⟩
  have : aux_sym_8737 ℚ (aux_decl_436 0 (s.aux_sym_8675 20)) χ 0 := ⟨aux_sym_10046⟩
  obtain ⟨g, aux_sym_8265, k, rfl, aux_sym_4544⟩ := aux_le_lem_54 (s := aux_decl_436 0 (s.aux_sym_8675 20)) h χ p
  have : aux_sym_2733 s g 2 := ⟨aux_sym_8265.trans (aux_sym_5 s _ _)⟩
  have : aux_sym_2733 (aux_sym_10768 (s.aux_sym_8675 22)) g 0 := ⟨aux_sym_5 s _ 22⟩
  have : aux_sym_2733 (aux_sym_10768 (s.aux_sym_8675 22)) r 0 := ⟨aux_sym_5 s _ 22⟩
  have : aux_sym_8737 ℚ (aux_sym_10768 (s.aux_sym_8675 22)) k.χ 0 := ⟨aux_lem_25768 aux_sym_10046 s.up⟩
  have : ∀ j, aux_sym_8737 ℚ (aux_sym_10768 (s.aux_sym_8675 22)) (k.F j) 0 := fun j => ⟨aux_lem_25768 (aux_sym_4544 j).1.al ((aux_le_lem_3177 4 _ _).trans
    ((ack_le_ack (by omega) (aux_sym_5 s (s.aux_sym_326 20 + (20 * (r * n) + 20)) 21)).trans (st (j := 1) 22 (by omega))))⟩
  have aux_sym_6327 := aux_lem_21112 (s := aux_sym_10768 (s.aux_sym_8675 22)) k fun j => (aux_sym_4544 j).2
  obtain ⟨⟨_, aux_sym_9779, E, ρ, π, e, sg, pr⟩, rfl, aux_sym_6198⟩ := aux_sym_7690 g ⟨m, L', _, a.aux_sym_8060 h⟩ _ (aux_sym_5 s _ 8) ⟨s.aux_sym_8675 8, aux_lem_8071 c1 s.up, aux_sym_10146⟩
  obtain ⟨ε, e1, e2⟩ := aux_sym_240 x.G.f.fld_267 x.l.aux_sym_1008 x.l.fld_558 x.l.aux_sym_8447 h aux_sym_6589 hs a k S p (sg := sg) (pr := pr)
    (connectedComponentIn_eq ((complex_iff_lem_17 h₀ aux_sym_6589 hs).2 ⟨y, q, _, aux_sym_6589, _, hs, rfl⟩))
  have := fun i : Fin n => (inferInstance : aux_sym_8737 ℚ (aux_sym_10768 (s.aux_sym_8675 22)) (Pi.single i 1 : aux_sym_3583 n ℚ) 1)
  refine ⟨g, r, _, _, ε, aux_sym_10448 _, aux_sym_5 s _ _, aux_lem_4814 aux_sym_6198 ((aux_sym_6786 8).trans_le s.up), fun i j => (congrArg (aux_sym_1701 _ <| · i j) e2).mpr (aux_sym_8505 (c2 (i, j, ())) s.up),
    fun i => (congrArg (fun f : _ →ₗ[ℚ] _ => AuxNs4330 _ (f _)) e1).mpr (aux_lem_33514 (aux_sym_6327 _).2 (st 99 (by omega))),
    Submodule.map_le_iff_le_comap.2 ((aux_sym_10448 22).2.2.2.trans (Submodule.span_le.2 fun z o => ?_))⟩
  have : aux_sym_8737 ℚ (aux_sym_10768 (s.aux_sym_8675 22)) z 1 := ⟨aux_lem_25768 (aux_lem_25816 o.2) (P.aux_le_lem_2368 1 _)⟩
  have : aux_sym_8737 ℚ s (k.s ℚ z) 26 := ⟨aux_lem_25768 (aux_sym_6327 z).1.al (st 26 (by omega))⟩
  choose c hc using fun i j => den AuxNs366.aux_sym_1298 (aux_decl_274 s 26 (q := k.s ℚ z i j))
  rw [SetLike.mem_coe, Submodule.mem_comap, ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (s.aux_sym_326 26).factorial_ne_zero)]
  refine Submodule.subset_span ⟨Submodule.smul_mem _ _ ⟨z, o.1, rfl⟩, of c, fun i j => aux_le_lem_2999 AuxNs366.aux_sym_1298 ?_, Matrix.ext hc⟩
  rw [of_apply, hc]
  exact aux_decl_274 s 99
end AuxNs5875.E
