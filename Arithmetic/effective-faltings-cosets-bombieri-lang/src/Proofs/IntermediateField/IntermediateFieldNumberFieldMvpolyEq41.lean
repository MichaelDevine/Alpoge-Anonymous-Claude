import Proofs.IntermediateField.IntermediateFieldNumberFieldList
import Proofs.Scheme.SchemeIntermediateFieldNumberField35
import Proofs.Matrix.MatrixDetTrace18
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq13
import Proofs.NumberField.NumberFieldMatrixDetExists

section

open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5192 aux_sym_4781.AuxNs5197
namespace AuxNs4304

open Filter Topology MvPolynomial

theorem complex_eq_of_analytic_eventually_lem {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Δ : AddSubgroup D} {Λ : AddSubgroup E}
    (discrete : ∀ᶠ v in 𝓝 0, v ∈ Λ → v = 0) {K : Set D} (hK : IsCompact K) (cover : ∀ z, ∃ w ∈ K,
      z - w ∈ Δ)
    {G : D → E ⧸ Λ} (periodic : ∀ z, ∀ v ∈ Δ, G (z + v) = G z)
    (lift : ∀ w, ∃ P : D → E, AnalyticAt ℂ P w ∧ ∀ᶠ z in 𝓝 w, G z = P z) :
    ∃ T : D →L[ℂ] E, ∀ z, G z = G 0 + T z := by
  have aux_sym_1626 {P Q : D → E} {w} (aux_sym_6792 : ContinuousAt P w) (aux_sym_5078 : ContinuousAt Q w) (hP : ∀ᶠ z in 𝓝 w,
    G z = P z)
      (hQ : ∀ᶠ z in 𝓝 w, G z = Q z) : fderiv ℂ P w = fderiv ℂ Q w := by
    have m : ∀ᶠ z in 𝓝 w, P z - Q z ∈ Λ :=
      (hP.and hQ).mono fun z hz => QuotientAddGroup.eq_iff_sub_mem.1 (hz.1.symm.trans hz.2)
    rw [← fderiv_add_const (f := Q) (P w - Q w)]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [m, (tendsto_sub_nhds_zero_iff.2 (aux_sym_6792.sub aux_sym_5078).tendsto).eventually discrete] with z
      z₁ z₂
    exact eq_add_of_sub_eq' (sub_eq_zero.1 (z₂ (Λ.sub_mem z₁ m.self_of_nhds)))
  choose P aux_sym_7430 hP using lift
  have aux_sym_3679 (w) : (fun z => fderiv ℂ (P z) z) =ᶠ[𝓝 w] fderiv ℂ (P w) := by
    filter_upwards [(aux_sym_7430 w).eventually_analyticAt, (hP w).eventually_nhds] with z z₁ z₂
    exact aux_sym_1626 (aux_sym_7430 z).continuousAt z₁.continuousAt (hP z) z₂
  have d : Differentiable ℂ fun z => fderiv ℂ (P z) z := fun w =>
    (aux_sym_7430 w).fderiv.differentiableAt.congr_of_eventuallyEq (aux_sym_3679 w)
  obtain ⟨T, hT⟩ :=
    d.exists_const_forall_eq_of_bounded ((hK.image d.continuous).isBounded.subset (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, m⟩ := cover z
    obtain ⟨v, rfl⟩ : ∃ v, z = w + v := ⟨z - w, by abel⟩
    have c : ContinuousAt (fun x => x + v) w := by fun_prop
    refine ⟨w, hw, (aux_sym_1626 (aux_sym_7430 w).continuousAt ((aux_sym_7430 _).continuousAt.comp c) (hP w) ?_).trans
      (fderiv_comp_add_right v)⟩
    exact (c.eventually (hP (w + v))).mono fun x e => (periodic x v (by
      simpa using m)).symm.trans e))
  have lc : IsLocallyConstant fun z => G z - (T z : E ⧸ Λ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨r, r₀, hr⟩ :=
      Metric.eventually_nhds_iff_ball.1 ((aux_sym_7430 w).eventually_analyticAt.and (aux_sym_3679 w))
    filter_upwards [hP w, Metric.ball_mem_nhds w r₀] with z z₁ z₂
    rw [z₁, (hP w).self_of_nhds, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
    exact congrArg _ (Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := fun x =>
      P w x - T x)
      (convex_ball w r).isPreconnected
      (fun x hx => ((hr x hx).1.differentiableAt.sub T.differentiableAt).differentiableWithinAt)
      (fun x hx => by
        rw [fderiv_fun_sub (hr x hx).1.differentiableAt T.differentiableAt,
          (hr x hx).2.symm.trans (hT x),
          T.fderiv, sub_self, Pi.zero_apply]) z₂ (Metric.mem_ball_self r₀))
  exact ⟨T, fun z => eq_add_of_sub_eq (by simpa using lc.apply_eq_of_preconnectedSpace z 0)⟩

variable {g : ℕ} {ι : Type} [Fintype ι] {e : auxDef_6726 →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {f : (Fin g → ℂ) → ι → ℂ} {σ : RingAut ℂ}

private theorem iff_of_complex_lem_26 (h : AuxNs1904 e Λ f) {z z' w : Fin g →
    ℂ} (a : complexDef_228 f σ z w) : complexDef_228 f σ z' w ↔ z' - z ∈ Λ := by
  obtain ⟨c, a⟩ := a
  have c₀ := ne_zero_of_complex_lem_75 h a
  have a' (i) : σ (f z i) = c * f w i := congrFun a i
  rw [← h.inj]
  refine ⟨fun ⟨b, k⟩ => ⟨σ.symm (b / c), funext fun i => σ.injective ((congrFun k i).trans ?_)⟩,
    fun ⟨b, k⟩ => ⟨σ b * c, funext fun i => by simp [k, a', mul_assoc]⟩⟩
  simp [a', ← mul_assoc, c₀]

theorem complex_analytic_eq_lem_12 (h : AuxNs1904 e Λ f) {Z W : (Fin g → ℂ) → Fin g →
    ℂ} (aux_sym_5944 : ∀ w, complexDef_228 f σ (Z w) w)
    (hW : ∀ z, complexDef_228 f σ z (W z)) (y : Fin 2 → Fin g → ℂ) :
      ∃ P : _ → Fin g → ℂ, AnalyticAt ℂ P y ∧
      ∀ᶠ x in 𝓝 y, (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = P x := by
  obtain ⟨p, d, hom, ne, law⟩ :=
    h.of_complex_lem_801 h (.proj 0 + .proj 1 : (Fin 2 → Fin g → ℂ) →L[ℂ] Fin g → ℂ)
    (fun z hz => add_mem (hz 0) (hz 1)) (Z ∘ y)
  let F (x : Fin 2 → Fin g → ℂ) (i) :=
    eval₂ (σ.toRingHom.comp e) (fun s : Σ _ : Fin 2, ι => f (x s.1) s.2) (p i)
  have aux_sym_5884 : Differentiable ℂ F := differentiable_pi.2 fun i => complex_deriv_of_mvpoly_lem_26 _
    (v := fun (x : Fin 2 → Fin g → ℂ) (s : Σ _ : Fin 2, ι) => f (x s.1) s.2)
    (fun s => (differentiable_pi.1 h.diff s.2).comp (differentiable_apply s.1)) (p i)
  have aux_sym_624 : AnalyticAt ℂ F y :=
    complex_of_deriv_lem_2 isOpen_univ aux_sym_5884.differentiableOn y trivial
  choose c hc using aux_sym_5944
  have conj (x : Fin 2 → Fin g → ℂ) (i) :
    σ (eval₂ e (fun s : Σ _ : Fin 2, ι => f (Z (x s.1)) s.2) (p i)) =
      (d.prod fun j n => c (x j) ^ n) * F x i := (eval₂_comp_left σ.toRingHom e _ (p i)).trans
    (eval_prod_of_mvpoly_lem _ (hom i) (x := fun j => f (x j)) (x' :=
      fun j i => σ (f (Z (x j)) i)) fun j => hc (x j))
  clear_value F
  have value (x : Fin 2 → Fin g → ℂ) : ∃ a : ℂ, F x = a • f (W (Z (x 0) + Z (x 1))) := by
    obtain ⟨a, ha⟩ := law (Z ∘ x)
    obtain ⟨b, hb⟩ := hW (Z (x 0) + Z (x 1))
    refine ⟨(d.prod fun j n => c (x j) ^ n)⁻¹ * (σ a * b), funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc,
      eq_inv_mul_iff_mul_eq₀ (prod_ne_zero_lem_2 d fun j =>
      ne_zero_of_complex_lem_75 h (hc _)),
      ← conj, mul_assoc]
    exact (congrArg σ (congrFun ha i)).trans ((map_mul σ _ _).trans (congrArg _ (congrFun hb i)))
  have F₀ : F y ≠ 0 := fun z => ne (funext fun i => σ.injective ((conj y i).trans (by simp [z])))
  obtain ⟨a, ha⟩ := value y
  obtain ⟨P, q, aux_sym_7430, -, -, aux_sym_7565⟩ :=
    AuxNs1173.aux_lem_7012 ⟨h.diff, h.ne, h.aux_sym_8220, h.inj, h.aux_sym_1588⟩ (W (Z (y 0) + Z (y 1)))
    (left_ne_zero_of_smul (ha.symm.trans_ne F₀))
  rw [← ha] at aux_sym_7430 aux_sym_7565
  refine ⟨P ∘ F, aux_sym_7430.comp aux_sym_624, ?_⟩
  filter_upwards [aux_sym_624.continuousAt.eventually aux_sym_7565, aux_sym_624.continuousAt.eventually_ne F₀] with x k x₀
  obtain ⟨b, hb⟩ := value x
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨b⁻¹ * q (F x), ?_⟩)
  rw [mul_smul, Function.comp_apply, ← k ⟨_, b, hb⟩, hb,
    inv_smul_smul₀ (left_ne_zero_of_smul (hb.symm.trans_ne x₀))]

theorem aux_exists_lem_478 (h : AuxNs1904 e Λ f) (aux_sym_10976 : ∀ z, ∃ w,
    complexDef_228 f σ z w) (aux_sym_1139 : ∀ w, ∃ z, complexDef_228 f σ z w)
    (origin : complexDef_228 f σ 0 0) : ∃ φ : _ ⧸ Λ →+ _ ⧸ Λ, complexDef_164 f σ φ := by
  refine exists_of_complex_lem_26 h aux_sym_10976 (fun z w z' w' a a' => ?_) fun _ _ => id
  choose W hW using aux_sym_10976
  choose Z aux_sym_5944 using aux_sym_1139
  have law {z z' u} (x : Fin 2 → Fin g → ℂ) (a : complexDef_228 f σ z (x 0))
    (a' : complexDef_228 f σ z' (x 1)) :
      complexDef_228 f σ (z + z') u ↔ (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = u := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine iff_of_complex_lem_99 h ((iff_of_complex_lem_26 h (hW _)).2 ?_)
    rw [add_sub_add_comm]
    exact add_mem ((iff_of_complex_lem_26 h (aux_sym_5944 _)).1 a) ((iff_of_complex_lem_26 h (aux_sym_5944 _)).1 a')
  obtain ⟨C, hC, cover⟩ := h.aux_sym_1588
  choose r hr cover using cover
  obtain ⟨T, hT⟩ := complex_eq_of_analytic_eventually_lem (Δ := .pi Set.univ fun _ : Fin 2 => Λ)
    (AuxNs1173.eventually_nhds_eq_zero_lem ⟨h.diff, h.ne, h.aux_sym_8220, h.inj, h.aux_sym_1588⟩) (isCompact_univ_pi fun _ => hC)
    (fun x => ⟨r ∘ x, fun j _ => hr _, fun j _ => cover _⟩)
    (fun x v aux_sym_6589 => (law (x + v) ((iff_of_complex_lem_99 h (aux_sym_5944 _)).2 (by
      simpa using aux_sym_6589 0 trivial))
      ((iff_of_complex_lem_99 h (aux_sym_5944 _)).2 (by
        simpa using aux_sym_6589 1 trivial))).1 (hW _)) (complex_analytic_eq_lem_12 h aux_sym_5944 hW)
  have zero := (law (u := 0) 0 origin origin).1 (by rwa [add_zero])
  have left := (law (u := w) ![w, 0] a origin).1 (by rwa [add_zero])
  have right := (law (u := w') ![0, w'] origin a').1 (by rwa [zero_add])
  rw [hT, zero, QuotientAddGroup.mk_zero, zero_add] at left right
  rw [law ![w, w'] a a', hT, zero, QuotientAddGroup.mk_zero, zero_add, QuotientAddGroup.mk_add,
    ← left, ← right,
    ← QuotientAddGroup.mk_add, ← map_add]
  simp

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5197
namespace AuxNs4304

theorem linear_map_complex_iff_of_number_field_lem (K : intermediateFieldDef_13) [NumberField K] {e : aux_sym_7787 →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : AuxNs1173 f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, AuxNs352 e y (f z))
    (aux_sym_940 : ∀ σ : ringHomSubgroupDef (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : SchemeStruct7 K) (F : AuxNs4899 A e g) (c : AuxNs6103 A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, AuxNs352 e y (f z) → ∃ P,
        AuxNs3789.ringHomDef_94 A e rfl P = F.exp (T z)) ∧
        (∀ (P : algHomDef_172 A) y z, AuxNs3789.ringHomDef_94 A e rfl P = F.exp (T z) →
          (c.AuxNs2941 P.schemeRingHomDef y ↔ AuxNs352 e y (f z))) ∧
        ∀ (P : algHomDef_172 A) (y : Fin m → aux_sym_7787) (s : auxDef_1946 K),
          c.AuxNs2941 P.schemeRingHomDef y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : AuxNs1904 e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
  obtain ⟨B, c, u, hu⟩ := tor.alg_hom_exists_of_complex_lem K fun σ hσ => by
    let τ : ringHomSubgroupDef (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine aux_exists_lem_478 tor (aux_sym_940 τ).2 (fun w => ?_) (aux_sym_940 τ).1
    obtain ⟨z, a, q⟩ := (aux_sym_940 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (ne_zero_of_complex_lem_75 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : auxDef_10826 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrank_complex_eq_lem_4 tor).trans (by simp)
  obtain ⟨F⟩ := ((aux_lem_23764 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.complex_eq_of_alg_hom_lem_2 tor (w := F.exp) ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.aux_sym_3151, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun P y s (k : c.AuxNs3792 P.schemeRingHomDef y) => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.complex_iff_lem_82 z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).iff_of_scheme_lem_14.1 (AuxNs1505.AuxNs3792.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      AuxNs1505.AuxNs3792.aux_sym_188 c (algebraMap K aux_sym_7787) e (P := (u z).aux_sym_4280)
      ((hu.co z).iff_of_scheme_lem_14.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      injective_of_ring_hom_complex_lem_3 B e ((AuxNs5425.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · have k' : c.AuxNs3792 (s • P).schemeRingHomDef fun i => s.1 (y i) :=
      AuxNs1505.AuxNs3792.map c (s.1 : aux_sym_7787 →+* aux_sym_7787) k
    refine ⟨fun q i j => ?_, fun q => AuxNs1505.AuxNs3792.ext c (P := (s • P).aux_sym_4280)
      (Q := P.aux_sym_4280) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.iff_of_scheme_lem_14.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.iff_of_scheme_lem_14.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero),
        funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix NumberField IntermediateField

def AuxNs4074 (n : ℕ) (u : aux_sym_7787) (v : Set aux_sym_7787) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def auxDef_9686 (n : ℕ) {g : ℕ} (y : auxDef_246 (Fin g) 8 → aux_sym_7787) : Prop :=
  ∀ a b : auxDef_246 (Fin g) 8,
    AuxNs4074 n (y a) (y '' {b' | ∃ t, auxDef_12637 b' = auxDef_12637 b + 2 • t})

def ringHomPrimeDef_8 (n : ℕ) (z : aux_sym_7787) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p) (γ : RingAut aux_sym_7787),
  n < p → ringHomPrimeNormDef_6 ι 1 γ → γ z = z

def ringHomComplexDef {g N M s : ℕ} (w : auxDef_246 (Fin g) s → auxDef_246 (Fin g) N → aux_sym_7787) : Prop :=
  ∃ (e : aux_sym_7787 →+* ℂ) (Ω : _) (κ : ℂ),
  AuxNs628 Ω ∧ κ ≠ 0 ∧ ∀ l b, aux_sym_296 N Ω (aux_decl_185 M (auxDef_12637 l)) b = κ * e (w l b)

structure AuxNs5881 (g k m : ℕ) where
  classes : Set (auxDef_246 (Fin g) k)
  table : auxDef_246 (Fin g) (16 * k * aux_sym_608 g k) → auxDef_246 (Fin g) (16 * k) → aux_sym_7787
  aux_sym_1156 : auxDef_246 (Fin g) 8 → aux_sym_7787
  value : Fin m → auxDef_246 (Fin g) (16 * k * aux_sym_608 g k) → aux_sym_7787
  origin : Fin m → aux_sym_7787
  aux_sym_4531 : List ((Fin (auxDef_1742 g (16 * k)) → Fin m) → aux_sym_7787)

namespace AuxNs5881

variable {g k m : ℕ} (c : AuxNs5881 g k m)

def auxDef_11207 (b : auxDef_246 (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (auxDef_12637 b).1 ⬝ᵥ (auxDef_12637 a).2 - (auxDef_12637 b).2 ⬝ᵥ
    (auxDef_12637 a).1

structure AuxNs91 (K : intermediateFieldDef_13) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, auxDef_12637 a = 0
  aux_sym_6334 : ringHomComplexDef (M := aux_sym_608 g k) c.table
  aux_sym_2770 : Submodule.span aux_sym_7787 (Set.range c.value) = Submodule.span aux_sym_7787 ((fun b l =>
    c.table l b) '' {b | c.auxDef_11207 b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔
    v ∈ Submodule.span aux_sym_7787 {Q | Q ∈ c.aux_sym_4531}
  aux_sym_1762 : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.aux_sym_4531, ∀ μ, Q μ ∈ K
  zero : ∀ l, auxDef_12637 l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', auxDef_12637 b' = (2 * k) • auxDef_12637 b → c.table l b' = c.aux_sym_1156 b
  aux_sym_5199 : auxDef_9686 n c.aux_sym_1156
  aux_sym_6812 : ∀ l, ∀ a ∈ c.classes, ∀ t,
    auxDef_12637 l = (4 * aux_sym_608 g k) • (auxDef_12637 a + k • t) →
    ∀ i j, ringHomPrimeDef_8 n (c.value i l / c.value j l)

def aux_sym_270 (H : ℕ) : Prop :=
  k + m + c.aux_sym_4531.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.aux_sym_4531, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
    (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def AuxNs566 {K : intermediateFieldDef_13} (A : SchemeStruct7 K) : Prop :=
  ∃ ch : AuxNs6103 A.X (Fin m), ch.AuxNs2941 (0 : algHomDef_172 A).schemeRingHomDef c.origin ∧
  ∀ y : Fin m → aux_sym_7787, (∃ P : algHomDef_172 A, ch.AuxNs2941 P.schemeRingHomDef y) ↔ y ≠ 0 ∧
    ∀ Q ∈ c.aux_sym_4531, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end AuxNs5881

def numberFieldRingHomComplexDef_6 : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A : SchemeStruct7 K) (e : aux_sym_7787 →+* ℂ) g
  (F : AuxNs4899 A e g) Ω k n
  (y : auxDef_246 (Fin g) 8 → aux_sym_7787), 2 ≤ n → k ≠ 0 → AuxNs769 F.exp.ker Ω k →
    AuxNs352 e y (aux_sym_1156 8 Ω) →
  (auxDef_3244 g n A ↔ auxDef_9686 n y ∧
    ∀ (w : auxDef_10727 K) (E : aux_decl_879 w) (s : auxDef_1946 K) (P : algHomDef_172 A), n < E.p →
    ringHomPrimeNormDef_6 E.e 1 s.1 → 4 • P = 0 → s • P = P)

def submoduleComplexDef_5 : Prop :=
  ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : aux_sym_280 g k C Γ) F, X.AuxNs431 F →
  F ∈ Submodule.span ℂ (Set.range X.aux_decl_183)

def numberFieldPrimeDef : Prop := ∀ (L : intermediateFieldDef_13) [NumberField L] (n : ℕ),
  (∀ z ∈ L, ringHomPrimeDef_8 n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

end AuxNs4304

end
