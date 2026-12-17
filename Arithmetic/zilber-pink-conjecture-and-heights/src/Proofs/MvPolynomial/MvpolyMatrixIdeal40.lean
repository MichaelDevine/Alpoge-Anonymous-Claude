import Proofs.MvPolynomial.MvpolyMatrixIdeal42
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealRingHom23
import Proofs.PowerSeries.PowerSeriesMatrixIdeal5
import Proofs.Matrix.MatrixIdealSubring
import Proofs.MvPolynomial.MvpolyMatrixIdeal31
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_6650
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54 MvPolynomial
open Lie (AuxNs120)
open Ideal (mem_span_singleton)
def ringHomFinsetDef : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 28)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e _ => ∀ N, ∃ s : Finset (aux_sym_4702 e), ↑s ⊆ AuxNs420 p e.H e.μ e.ringHomDef_149 N ∧ ringHomDef_123 e (4 * N + 1) fun {L _ U _} I =>
  ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' Γ, ringHomDef_130 N a' κ (z.comp I.x) x' Γ → ∃ n ∈ s, ∃ g, IsUnit g ∧ Γ = g * n * I.e.map z
theorem aux_lem_12370 (w : auxDef_6781) (aux_sym_7331 : subringDef_25) (aux_sym_3549 : ringHomDef_30) (fb : derivationIdealRingHomDef) (cn : ringHomDef_80) (aux_sym_8265 : finsetDef_333) (lt : ringHomDef_162) (aux_sym_638 : auxDef_7714) : ringHomFinsetDef := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( aux_lem_13796 (aux_lem_19660 aux_sym_7331) <| aux_lem_13796 aux_sym_3549 <|
    aux_lem_13796 (aux_lem_19660 (aux_lem_30201 fb)) <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 cn)) <| aux_lem_13796 (aux_lem_19660 aux_sym_8265) <| aux_lem_13796 (aux_lem_19660 lt) <| aux_lem_13796 aux_sym_638 <|
    of_prime_lem_150 fun D C p _ e _ h3 _ ⟨E₀, aux_sym_638⟩ _ lt _ aux_sym_8265 _ cn _ fb _ aux_sym_3549 _ aux_sym_7331 N => by
  obtain ⟨s, aux_sym_4278, s2⟩ := (aux_sym_8265 N).2
  refine ⟨s, aux_sym_4278, fun M c a m U φ I l _ a' m' κ z x' Γ ⟨α, y, o, t⟩ => ?_⟩
  obtain ⟨-, aux_sym_9569, -, h_step_45741, -⟩ := w.2 p e.toLoc
  have ok := ((aux_sym_3549 _ a m).2 _ l).1
  obtain ⟨⟨u, -⟩, -, -, G, aux_sym_8144, g2⟩ := I.fr
  obtain ⟨v, v1, v2, v3⟩ := I.ok.2.2
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, -, hν, aux_sym_7858, ⟨a1, a2, a3⟩, aux_sym_8407, -⟩ := aux_decl_638 aux_sym_638 c m m' o t
  obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => aux_injective_lem_273 _ (DFunLike.congr_fun e1 f)
  obtain rfl : Γ = ε'⁻¹ * (r * aux_sym_2809 p e.H e.μ N ν e.W * ε) := Matrix.map_injective (aux_injective_lem_273 e.toLoc) aux_sym_7858
  obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.ringHomDef_149 (z.comp I.x) aux_sym_9569 h_step_45741
  have k := (((cn _ _ _ ok e.W rfl e.ringHomDef_149 U (aux_sym_8840 w _) h_step_45741).2 _ I).2 _ _ z Z aux_sym_9569 h_step_45741 q).1 (aux_lem_16016 a1.1 a2 (aux_lem_29681 _) (a3 _ ⟨_, l, q⟩))
  have ae := of_ring_hom_lem_48 (aux_decl_274 u) z
  have ar := aux_decl_274 (aux_sym_7331.1 r (Submonoid.mem_sup_left hr.1))
  have wn : aux_sym_1456 p e.H e.μ ⊤ (aux_sym_2935 p e.H e.μ e.W) := ⟨1, aux_lem_28096, (mul_one _).symm⟩
  have hσ := hr.2
  obtain ⟨r, rfl⟩ := aux_eq_lem_5265 hr.1
  have cm : AuxNs4985 e.ringHomDef_149 (aux_sym_2935 p e.H e.μ e.W * ex e.H 0 * v.map z) (aux_sym_2935 p e.H e.μ e.W)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) := by
    have := aux_lem_2262 (aux_lem_28022 ae.1.1 (of_ring_hom_lem_214 g2 k)) (a3 _ ⟨_, l, aux_lem_18129 aux_sym_8144 k⟩)
    rw [v3, Matrix.map_mul, eq_of_ring_hom_lem_222] at this
    rw [AuxStruct77.aux_eq_lem_5043, mul_one]
    refine aux_lem_2262 this ?_
    rw [AuxNs4985, Matrix.map_mul, hσ, diagonal_map (map_zero _), diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [map_pow, map_natCast]
    exact commute_diagonal _ _
  obtain ⟨x, x1, g, aux_sym_9368, aux_sym_9616⟩ : ∃ x ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N, ∃ g, AuxNs120 e.H.L g ∧ aux_sym_7757 e.ringHomDef_149 (aux_sym_2935 p e.H e.μ e.W * ex e.H 0 * v.map z)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) N = g * x := lt e.W (.id _) e.ringHomDef_149 N 0 (v.map z) _ _ ⟨aux_sym_9569, (aux_sym_8840 w _).2.2.1, h_step_45741, rfl, ring_hom_lem_20⟩ (fun _ h => absurd rfl h) (of_ring_hom_lem_48 v1 z)
    (fun i j => mem_span_singleton.2 (by
      rw [← Matrix.map_one z (map_zero z) (map_one z), ← Matrix.map_sub _ (map_sub z)]; exact aux_lem_25522 z (mem_span_singleton.1 (v2 i j))))
    (aux_lem_23276 (aux_sym_8164 e.toAuxStruct242) aux_sym_9569.1 wn (aux_lem_29681 _)) ⟨⟨⟨_, aux_decl_274 (of_ring_hom_lem_48 v1 z).1, by rw [AuxStruct77.aux_eq_lem_5043, mul_one]⟩, wn⟩,
      aux_lem_6271 ar (aux_lem_23452 hν) (aux_lem_31527 (aux_decl_274 a1) (aux_lem_28887 ae)), cm⟩
  have it : ∀ N, aux_decl_495 e.ringHomDef_149 (aux_sym_2935 p e.H e.μ e.W) N = aux_sym_2935 p e.H e.μ e.W ^ N := fun N => by
    induction N with
    | zero => rfl
    | succ N ih => rw [ring_hom_eq_lem_66, eq_of_ring_hom_lem_222, ih, pow_succ']
  have aux_sym_4684 : aux_sym_2935 p e.H e.μ e.W ^ N * (diagonal r * diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) =
      diagonal r * aux_sym_2809 p e.H e.μ N ν e.W := by
    rw [aux_sym_2935, aux_sym_2809, diagonal_pow, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.pow_apply, mul_left_comm, ← pow_mul, ← pow_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 2
    have h1 := abs_le.1 (hν i)
    have h2 := abs_le.1 (aux_sym_8164 e.toAuxStruct242 i)
    obtain h | h | h : e.H.wt i ⬝ᵥ e.μ = -1 ∨ e.H.wt i ⬝ᵥ e.μ = 0 ∨ e.H.wt i ⬝ᵥ e.μ = 1 := by omega
    all_goals rw [h]; norm_num; omega
  rw [aux_sym_7757, ← ring_hom_eq_lem_82 cm, it, ← mul_assoc, aux_sym_4684] at aux_sym_9616
  obtain ⟨n, ⟨n1, g', aux_sym_6544, rfl⟩, -⟩ := s2 x x1
  refine ⟨n, n1, ε'⁻¹ * (g * g'), (aux_lem_28887 (aux_decl_274 aux_sym_8407)).1.1.mul (aux_sym_9368.1.mul aux_sym_6544), ?_⟩
  rw [← nonsing_inv_mul_cancel_right _ ε (det_lem_27 ae), ← mul_assoc _ _ (I.e.map z), aux_sym_9616]
  simp only [mul_assoc])
theorem aux_lem_13941 (w : auxDef_6781) (aux_sym_2 : ringHomSumDef) (cl : auxDef_3369) (aux_sym_10091 : aux_sym_8415) (aux_sym_4847 : mvpolyDetRingHomDef) (un : auxDef_7272) (nb : ringHomDef_182) (aux_sym_638 : auxDef_7714) (aux_sym_6886 : ringHomCoprimeDef_2) (aux_sym_4243 : ringHomDef_26) (sp : ringHomSumDef_2) (aux_sym_5923 : idealDef_77)
    (pr : ringHomDef_127) (aux_sym_1323 : auxDef_8054) (aux_sym_1492 : ringHomFinsetDef) : ringHomDef_113 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( aux_lem_13796 nb <| aux_lem_13796 aux_sym_638 <| aux_lem_13796 aux_sym_6886 <| aux_lem_13796 aux_sym_4243 <| aux_lem_13796 sp <| aux_lem_13796 aux_sym_5923 <| aux_lem_13796 pr <| aux_lem_13796 aux_sym_1323 <| aux_lem_13796 aux_sym_1492 <|
    of_prime_lem_150 fun D _ p _ e _ h3 _ aux_sym_1492 _ aux_sym_1323 _ pr _ aux_sym_5923 _ sp _ aux_sym_4243 _ aux_sym_6886 _ ⟨E₀, aux_sym_638⟩ _ nb N M c a m U φ I l aux_sym_6170 a' m' κ h_step_42506 O _ χ z x' Γ o h => by
  have aux_sym_8840 := aux_sym_8840 w e.toLoc
  obtain ⟨s, s1, s2⟩ := aux_sym_1492 N
  haveI := o.2.1.isPrime
  choose b κ' V π y g sh Q using fun n : s => (aux_sym_5923 N M c a m U φ I l aux_sym_6170 n (s1 n.2) ((aux_sym_6695 p O).comap z) (Ideal.comap_isPrime _ _))
    (aux_sym_6671.aux_sym_6522.aux_le_lem z (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, aux_sym_783, aux_sym_6589⟩ := ring_hom_eq_of_ideal_finset_lem aux_sym_8840 aux_sym_4847 un o z V π (fun n => ⟨(sh n).2.2.1, Q n⟩) .univ
  choose v aux_sym_6589 using fun n => aux_sym_6589 n (Finset.mem_univ n)
  by_contra ne
  have hT := ((aux_sym_6886 _ N a m a' m' κ O _ _ x' Γ).2 h).1 T i
  have P0 : ∀ n b κ' V π y g, AuxStruct242 N b κ' I n V π y g → ∀ t ∈ V.aux_sym_4509, ∀ ξ u, IsUnit u → ringHomDef_130 N a' κ (t.comp (π.comp I.x)) ξ
      (u * n * I.e.map (t.comp π)) → ∃ r, (g * n.map V.j * I.e.map π).map t = r * (u * n * I.e.map (t.comp π)) ∧
        AuxNs5395 e 0 a' b (κ' * κ⁻¹) (.id _) ξ (t.comp y) r := fun n b κ' V π y g k t t0 ξ u u0 q => by
    have : (g * n.map V.j * I.e.map π).map t = g.map t * u⁻¹ * (u * n * I.e.map (t.comp π)) := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map V.j).map t = n from Matrix.ext fun _ _ => DFunLike.congr_fun t0 _, mul_assoc u,
        mul_assoc _ u⁻¹, nonsing_inv_mul_cancel_left _ _ (aux_sym_1904 u0), mul_assoc]
      rfl
    exact ⟨_, this, aux_sym_1323 M c a m a' m' b k.1 N κ h_step_42506 κ' k.2.1 V _ y _ k.2.2.2.2 t t0 ξ _ _
      ((k.2.2.2.1.1.map t.mapMatrix).mul (isUnit_nonsing_inv_iff.2 u0)) this q⟩
  obtain ⟨g₀, hg⟩ := aux_lem_2414 e.ι (aux_injective_lem_273 _) e.ι.range.subtype fun r => r.2
  have aux_sym_918 : ∀ (b : aux_sym_9729 e (3 * M)) (j : e.W →+* T) ξ, aux_sym_7730 e b j ξ ↔ AuxNs6498.ringHomSubringDef_7 b (j.comp g₀) ξ := fun b j ξ => exists₃_congr fun x y E =>
    and_congr_right fun _ => forall₂_congr fun r _ => ⟨fun ⟨u, k, k'⟩ => ⟨⟨_, u, rfl⟩, k, k'.trans
      (congrArg j (aux_injective_lem_273 _ (DFunLike.congr_fun hg ⟨_, u, rfl⟩)).symm)⟩, fun ⟨u, k, k'⟩ => ⟨g₀ u, (DFunLike.congr_fun hg u).trans k, k'⟩⟩
  have W : ∀ n : s, ∃ (V : aux_sym_1547 e) (π : _) (v : V.S →+* T) (d : ℕ) (F : ℕ → MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V.S), aux_sym_10576 U V π ∧
      v.comp π = i.comp z ∧ ∀ k, (F k).eval₂ v (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ∣ (p : T) ^ d ∧ ∀ t ∈ V.aux_sym_4509, ∀ ξ u, IsUnit u →
        ringHomDef_130 N a' κ (t.comp (π.comp I.x)) ξ (u * n.1 * I.e.map (t.comp π)) →
          (p : e.W) ^ k ∣ (F k).eval₂ t (Sum.elim ξ fun r => (u * n.1 * I.e.map (t.comp π)) r.1 r.2) := fun n => by
    obtain ⟨aux_sym_9404, mk', hm, aux_sym_4870, fa⟩ := id (sh n)
    obtain ⟨i₁, f₁, c₁, -⟩ := e.fld_1150.fn _ a' m'
    obtain ⟨i₂, f₂, c₂, -⟩ := e.fld_1150.fn _ _ aux_sym_9404
    by_cases aux_sym_3 : ∀ r r', (v n).comp (y n) (f₂ r) * i.comp x' (f₁ r') = (v n).comp (y n) (f₂ r') * i.comp x' (f₁ r)
    swap
    · obtain ⟨r, aux_sym_3⟩ := not_forall.1 aux_sym_3
      obtain ⟨r', aux_sym_3⟩ := not_forall.1 aux_sym_3
      obtain ⟨d, hd⟩ := aux_lem_28916 aux_sym_783.1 aux_sym_783.2.1 (sub_ne_zero.2 aux_sym_3)
      refine ⟨V n, π n, v n, d, fun _ => C (y n (f₂ r)) * X (.inl (f₁ r')) - C (y n (f₂ r')) * X (.inl (f₁ r)), hm, aux_sym_6589 n, fun k =>
        ⟨by simpa using hd, fun t t0 ξ u u0 q => ?_⟩⟩
      obtain ⟨_, -, q⟩ := P0 _ _ _ _ _ _ _ (sh n) t t0 ξ u u0 q
      have := (sp M c a' m' _ _ aux_sym_8840.2.1 _ (aux_lem_15787 mk' (aux_lem_17792 h3 h_step_42506))).1 _ aux_sym_9404 _ _ _ _ _ _ _ q c₁ c₂ r' r
      simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, Sum.elim_inl, mul_comm (t _)]
      exact sub_eq_zero.2 this ▸ dvd_zero _
    have aux_sym_3939 := aux_sym_4243 M c a m _ aux_sym_9404 N _ _ _ _ _ fa
    have aux_sym_4775 : i.comp (z.comp U.j) = (v n).comp (V n).j := by rw [← hm.aux_sym_4775, aux_sym_6589 n]; rfl
    haveI := aux_sym_783.2.1
    obtain ⟨γ, hγ, c', aux_sym_9701, η, η', G, G', ζ, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799⟩ := e.fld_1150.aux_sym_3869 M c _ aux_sym_9404 a' m' i₂ f₂ i₁ f₁ c₂ c₁ T _ _ _ _ aux_sym_783.1.2 inferInstance
      (fun c' aux_sym_9701 x _ _ r _ k => ((nb M c c' aux_sym_9701).1 r k).1 x) ((aux_sym_918 _ _ _).1 (pr M c a m _ aux_sym_9404 N _ T _ _ _ _ aux_sym_783.1 aux_sym_783.2.1
        (((aux_sym_6886 _ N a m _ aux_sym_9404 _ _ _ _ _ _).2 aux_sym_3939.1).1 T (v n)))) ((aux_sym_918 _ _ _).1 (aux_sym_4775 ▸ pr M c a m a' m' N κ T _ _ _ _ aux_sym_783.1 aux_sym_783.2.1 hT)) aux_sym_3
    obtain ⟨V', π', ζ', v', r1, r2, rfl, -, fa'⟩ := aux_sym_3939.2.2.2.2.2.2 a' m' c' aux_sym_9701 γ hγ η G η' G' aux_sym_9003 aux_sym_6212 T (v n) ζ aux_sym_783.1.2 aux_sym_2337
    have aux_sym_1112 := aux_lem_15787 (aux_mem_lem_1566 h3 (aux_mem_lem_2415 hγ)) mk'
    have h_step_1658 : AuxStruct242 N a' _ I n V' (π'.comp (π n)) (ζ'.comp η') ((G' * G⁻¹).1.map ζ' * (g n).map π') := ⟨m', aux_sym_1112, hm.comp r1, (aux_lem_31527 (of_ring_hom_lem_48 (by
      rw [Units.val_mul, coe_units_inv]; exact aux_lem_31527 (aux_decl_274 (aux_lem_7767 aux_sym_6212).1) (aux_lem_28887 (aux_decl_274 (aux_lem_7767 aux_sym_9003).1))) _) (of_ring_hom_lem_48 (aux_decl_274 aux_sym_4870) _)).1, by
      rw [Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc] at fa'
      rw [← r1.1]; exact fa'⟩
    replace r2 : v'.comp (π'.comp (π n)) = i.comp z := by rw [← aux_sym_6589 n, ← r2]; rfl
    generalize (G' * G⁻¹).1.map ζ' * (g n).map π' = g' at h_step_1658
    obtain ⟨k, u, u', e1, e2⟩ := (sp M c a' m' _ (.id _) aux_sym_8840.2.1 _ (aux_lem_15787 aux_sym_1112 (aux_lem_17792 h3 h_step_42506))).2
    obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ : ∃ Z : MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V'.S,
        Z.eval₂ v' (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ≠ 0 ∧ (normDef_41 (3 * M) (aux_sym_4055 p (aux_sym_5088 γ) * κ' n * κ⁻¹) 1 → ∀ (t : V'.S →+* e.W) ξ,
          Z.eval₂ t (Sum.elim ξ fun r => (g' * n.1.map V'.j * I.e.map (π'.comp (π n))).map t r.1 r.2) = 0) := by
      by_cases cg : normDef_41 (3 * M) (aux_sym_4055 p (aux_sym_5088 γ) * κ' n * κ⁻¹) 1
      · replace cg := aux_lem_707 (fun _ => aux_lem_12701 h_step_42506) cg
        rw [mul_assoc, aux_eq_lem_16587 h3 h_step_42506.1, mul_one, one_mul] at cg
        obtain ⟨r, q⟩ := not_forall.1 fun q => ne ⟨T, _, ψ, i, n, s1 n.2, V', v', _, _, g', aux_sym_783,
          ⟨m', h_step_42506, h_step_1658.2.2.1, h_step_1658.2.2.2.1, h_step_1658.2.2.2.2.aux_decl_314 cg⟩, r2, aux_sym_4882, Matrix.ext q⟩
        obtain ⟨r', q⟩ := not_forall.1 q
        exact ⟨C ((g' * n.1.map V'.j * I.e.map (π'.comp (π n))) r r') - X (.inr (r, r')), by simpa [sub_eq_zero] using q,
          fun _ _ _ => by simp⟩
      · exact ⟨1, fun q => aux_sym_783.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [eval₂_one] at q; rw [q]; exact zero_mem _)),
          fun q => absurd q cg⟩
    obtain ⟨d, hd⟩ := aux_lem_28916 aux_sym_783.1 aux_sym_783.2.1 aux_sym_7014
    refine ⟨V', _, v', d, fun j => (∑ r, X (.inl (u r)) * C (ζ' (η' (u' r)))) ^ j * Z, h_step_1658.2.2.1, r2, fun j => ⟨?_, fun t t0 ξ u u0 q => ?_⟩⟩ <;>
      simp only [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_C, eval₂_X, Sum.elim_inl]
    · exact ((aux_lem_11361 aux_sym_783.1.2 isUnit_one (by rw [← aux_sym_4882]; simpa using of_ring_hom_lem_150 ((v'.comp ζ').comp η') e1)).pow j).mul_left_dvd.2 hd
    · obtain ⟨r, aux_sym_1323, aux_sym_1492⟩ := P0 _ _ _ _ _ _ _ h_step_1658 t t0 ξ u u0 q
      refine by_contra fun nd => ?_
      obtain ⟨-, rfl, cg⟩ := e2 _ _ _ aux_sym_1492 (aux_lem_4324 aux_sym_8840.2.1 aux_sym_8840.2.2.1 fun k => nd ((pow_dvd_pow_of_dvd k j).mul_right _)) inferInstance
      rw [← one_mul (u * _ * _), ← aux_sym_1323, aux_sym_619 cg, mul_zero] at nd
      exact nd (dvd_zero _)
  choose V π v d F aux_sym_3055 aux_sym_2416 aux_sym_9490 using W
  obtain ⟨V', τ, ρ, t1, t2, aux_sym_9222⟩ := aux_lem_17590 aux_sym_8840 aux_sym_10091 aux_sym_4847 V π aux_sym_3055 .univ
  obtain ⟨t, aux_sym_8421, aux_sym_9739⟩ := aux_sym_9222 T _ v aux_sym_783.1.2 aux_sym_2416
  have := aux_sym_2967 aux_sym_8840 aux_sym_2 cl a.aux_sym_4369 (eq_of_ring_hom_lem_131 w m) (x := τ.comp I.x) (aux_sym_6170.pull t1).1 t aux_sym_783.1 aux_sym_783.2.1 (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2)
    (fun ξ o => ∃ aux_sym_444 Γ', ringHomDef_130 N a' κ ξ aux_sym_444 Γ' ∧ o = Sum.elim aux_sym_444 fun r => Γ' r.1 r.2) (∑ n, d n + 1) (fun f k => by
      rw [← t1.aux_sym_4775, ← RingHom.comp_assoc, aux_sym_8421]
      exact of_ring_hom_coprime_lem aux_sym_638 c m m' hT _ f fun ξ aux_sym_444 Γ' q => k _ _ ⟨aux_sym_444, Γ', q, rfl⟩)
    (∏ n, MvPolynomial.map (ρ n (Finset.mem_univ n)) (F n (∑ n, d n + 1))) (by
      rintro r aux_sym_6612 _ ⟨ξ, Γ', q, rfl⟩
      obtain ⟨n, n1, u, u0, rfl⟩ := s2 M c a m U φ I l aux_sym_6170 a' m' κ (r.comp τ) ξ Γ' q
      rw [eval₂_prod]
      refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨n, n1⟩))
      rw [← t2 ⟨n, n1⟩ (Finset.mem_univ _)] at q t1 ⊢
      rw [eval₂_map]
      exact (aux_sym_9490 ⟨n, n1⟩ _).2 _ (((aux_sym_3055 _).aux_sym_4775 _).symm.trans ((t1.aux_sym_4775 r).trans aux_sym_6612)) ξ u u0 q)
  simp only [eval₂_prod, eval₂_map, aux_sym_9739] at this
  obtain ⟨r, hr⟩ := this.trans ((Finset.prod_dvd_prod_of_dvd _ _ fun n _ => (aux_sym_9490 n _).1).trans (Finset.prod_pow_eq_pow_sum _ _ _).dvd)
  exact aux_sym_783.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ⟨r, (aux_sym_783.1.1.pow _).1
    ((mul_one _).trans (hr.trans (by rw [pow_succ, mul_assoc])))⟩)))
theorem aux_lem_33022 (w : auxDef_6781) (rel : aux_sym_5566.subringDef_24) (aux_sym_2 : ringHomSumDef) (cl : auxDef_3369) (aux_sym_10091 : aux_sym_8415) (e1 : auxDef_12116) (aux_sym_4847 : mvpolyDetRingHomDef) (un : auxDef_7272) (fb : derivationIdealRingHomDef) (aux_sym_3549 : ringHomDef_30) (aux_sym_6886 : ringHomCoprimeDef_2)
    (cn : ringHomDef_80) (aux_sym_8265 : finsetDef_333) (lt : ringHomDef_162) (nb : ringHomDef_182) (aux_sym_638 : auxDef_7714) (aux_sym_4243 : ringHomDef_26) (on : auxDef_13155) (sp : ringHomSumDef_2) (aux_sym_5923 : idealDef_77) : ringHomDef_113 :=
  aux_lem_13941 w aux_sym_2 cl aux_sym_10091 aux_sym_4847 un nb aux_sym_638 aux_sym_6886 aux_sym_4243 sp aux_sym_5923 (aux_lem_1519 w aux_sym_2 cl aux_sym_10091 e1 nb aux_sym_638) (aux_sym_4278 aux_sym_4243 on) (aux_lem_12370 w (aux_lem_4660 w rel) aux_sym_3549 fb cn aux_sym_8265 lt aux_sym_638)
end aux_sym_6671.aux_sym_6390.aux_sym_6650
