import Proofs.Matrix.MatrixDetIdeal4
import Proofs.Matrix.MatrixIdealRingHom9
import Proofs.Matrix.MatrixRingHom2
import Proofs.PowerSeries.PowerSeriesLaurentIdeal2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs6655
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.aux_sym_6424 aux_sym_6650
open Lie (AuxNs120)
open MvPowerSeries (C constantCoeff)
open Ideal.Quotient (mk)

theorem aux_sym_4897 {p : ℕ} {e : Loc p} {r : aux_sym_7723 e} {R : Type} [CommRing R] {x : R →+* r.O} : AuxNs3229 r.ρ x ↔ ∀ f, ∃ s, (p : r.O) ∣ x f - r.ι s :=
  forall_congr' fun _ => r.res.2.2.2 _
section
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L N k : ℕ} {a b : aux_sym_9729 e L} {κ : aux_sym_5046 D.n (aux_sym_1633 p)} {U V T : aux_sym_1547 e}
  {φ : a.R →+* a.R} {I : aux_sym_10610 a U φ k} {n : aux_sym_4702 e}
theorem aux_sym_9867 {π} (h : aux_sym_10576 U V π) : (n.map U.j).map π = n.map V.j := congrArg (fun f : _ →+* _ => n.map f) h.1
theorem aux_lem_31184 (w : auxDef_6781) (aux_sym_5086 : aux_sym_7947) (aux_sym_4847 : mvpolyDetRingHomDef) {π y g ρ} (s : AuxStruct242 N b κ I n V π y g) (h : aux_sym_10576 V T ρ) :
    AuxStruct242 N b κ I n T (ρ.comp π) (ρ.comp y) (g.map ρ) := ⟨s.1, s.2.1, s.2.2.1.comp h, (of_ring_hom_lem_48 (aux_decl_274 s.2.2.2.1) ρ).1, by
  have := s.2.2.2.2.pull w aux_sym_5086 aux_sym_4847 h
  rwa [Matrix.map_mul, Matrix.map_mul, aux_sym_9867 h] at this⟩
theorem aux_iff_lem_1536 {I' : aux_sym_10610 a T φ k} {τ ω y g} (P : I.AuxNs1905 I' τ) (h : aux_sym_10576 T V ω) :
    AuxStruct242 N b κ I n V (ω.comp τ) y g ↔ AuxStruct242 N b κ I' n V ω y g := by
  unfold AuxStruct242
  rw [P.2.1, P.2.2.1]
  exact and_congr_right' (and_congr_right' (and_congr_left' ⟨fun _ => h, fun _ => P.1.comp h⟩))
end

def aux_sym_1448 : Prop := primeDef_117 fun {_ _ p _} e _ => ∀ (r : aux_sym_7723 e.toLoc) N, ringHomDef_123 e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N,
  ∀ b κ V π y g, AuxStruct242 N b κ I n V π y g → ∀ (f : U.S →+* aux_sym_4504.aux_sym_4890 1 e.W) (F : V.S →+* r.O), f.comp U.j = C → F.comp π = r.ι.comp f →
    AuxNs3229 r.ρ (F.comp y) → aux_sym_4191 π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
theorem aux_sym_9569 (w : auxDef_6781) (aux_sym_9957 : auxDef_8135) (aux_sym_3549 : ringHomDef_31) (aux_sym_6886 : ringHomCoprimeDef_3) (cn : ringHomDef_172) (aux_sym_4243 : ringHomDef_107) (hc : ringHomDef_139) (ld : auxDef_12837) : aux_sym_1448 :=
  aux_lem_24481 aux_sym_3549 <| aux_lem_24481 (toE (toP aux_sym_6671.aux_sym_6522.aux_sym_304)) <| aux_lem_24481 aux_sym_6886 <| aux_lem_24481 (toE (toP cn)) <| aux_lem_24481 aux_sym_4243 <| aux_lem_24481 hc <| aux_lem_24481 (toE ld) <| aux_lem_24481 (toE (toP aux_decl_292)) <|
    aux_decl_580 fun D _ p _ e _ _ _ ln _ ld _ hc _ aux_sym_4243 _ cn _ aux_sym_6886 _ fb _ aux_sym_3549 r N M aux_sym_3979 a m U φ I l _ n hn b κ V π y g ⟨m', _, hm, aux_sym_1524, F⟩ f Z hf aux_sym_5944 aux_sym_6129 => by
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := aux_sym_3549 _ b m'
  have ok := ((aux_sym_3549 _ a m).2 _ l).1
  have h_step_33489 := (k₁ _ l₁).1
  obtain ⟨I', pl⟩ := ((cn _ _ _ ok e.W rfl e.ringHomDef_149 U (aux_sym_8840 w _) (w.2 p _).2.2.2.1).2 _ I).1 V π hm
  obtain ⟨P, aux_sym_4494, cm, -⟩ := aux_sym_4243 M aux_sym_3979 a m b m' N κ V _ _ _ F
  obtain ⟨n1, aux_sym_6544⟩ := (ln _ (aux_sym_8840 w _).2.1).2 _ _ n hn
  have := aux_sym_7689.aux_sym_94 r
  have := aux_sym_7689.aux_sym_8438 r
  have i := IsFractionRing.injective r.O (FractionRing r.O)
  have := charZero_of_injective_algebraMap i
  have aux_sym_6886 := aux_sym_6886 _ N a m b m' κ _ V.j
  obtain ⟨A1, A2, -⟩ := (hc M aux_sym_3979 a m b m' N κ).2 (FractionRing r.O) _ _ _ _
    (((aux_sym_6886 _ _ _).1 _ ((algebraMap _ _).comp Z)).1 (((aux_sym_6886 _ _ _).2 P).2.1 V.pad).1)
  have z : ∀ c, (Z.comp (π.comp I.x)) c ∈ r.ι.range := fun c => ⟨_, (DFunLike.congr_fun aux_sym_5944 _).symm⟩
  have fl := F.fl
  have aux_sym_8971 := of_det_subring_lem (Z := r.ι.range) (β := r.ι.comp f) (g := g.map Z) (k := n.map U.j * I.e) (fun c => ⟨_, rfl⟩) (by
    rw [det_mul, map_mul, RingHom.map_det]
    exact ((aux_sym_6544 _ ((r.ι.comp f).comp U.j) r.aux_sym_3807.1.1).mul ((aux_sym_1904 I.fr.1.1.1).map _).isRegular).ne_zero) fun s t => by
      rw [← aux_sym_5944, RingHom.coe_comp, ← Matrix.map_map, ← Matrix.map_mul, Matrix.map_mul (f := π), aux_sym_9867 hm, ← mul_assoc]
      exact of_ring_hom_lem_103 i z (A2 s t)
  rw [← pl.2.2.1] at aux_sym_4494 cm fl
  rw [← pl.2.1] at cm fl
  obtain ⟨⟨⟨u, -⟩, -⟩, aux_sym_4725, aux_sym_5959, G, g1, g2⟩ := I'.fr
  have aux_sym_4565 := I'.ok.1.pad.2
  obtain ⟨⟨G', aux_sym_8244, -⟩, -⟩ := fb _ _ _ h_step_33489 V.S I'.c.φ y V.pad aux_sym_4565
  have q := mul_nonsing_inv_cancel_right _ (g * n.map V.j) (aux_sym_1904 u)
  exact ld r _ _ _ _ _ U V N I I' π n hn y g G' f Z ok h_step_33489 (aux_sym_9957 p _ b.R b.t ⟨b.aux_sym_6746, b.aux_sym_7045⟩ b.aux_sym_4369) pl aux_sym_1524
    (of_det_lem_7 (aux_decl_667 n1 _) (aux_sym_6544 _ _ V.pad.1) (of_det_lem_7 aux_sym_4725 (aux_sym_1904 u).isRegular aux_sym_4494)) (fun d => q ▸ aux_sym_6671.aux_sym_6522.aux_lem_4758 (aux_lem_9328 u (aux_sym_5959 d)) (fl φ φ₁ d)) aux_sym_8244
    (q ▸ aux_lem_2262 (aux_lem_28022 u g2) (g' := g * n.map V.j * I'.e) (cm V.S _ (.id _) G G' V.pad aux_sym_4565 ⟨φ, l, g1⟩ ⟨φ₁, l₁, aux_sym_8244⟩)) hf aux_sym_5944 aux_sym_6129
    (fun s => of_ring_hom_lem_103 i z (A1 s)) aux_sym_8971

def aux_sym_6501 : Prop := primeDef_117 fun {_ _ p _} e _ => ∀ N k, ringHomDef_123 e k fun I => ∀ n b κ V π y g, AuxStruct242 N b κ I n V π y g → ∀ z ∈ V.aux_sym_4509,
  ∀ z' : V.S →+* e.W, z.comp π = z'.comp π → (∀ i f, AuxNs6498.AuxStruct9 b i f → ∀ l, z (y (f l)) = z' (y (f l))) ∧
    ((∀ r, (p : e.W) ∣ z (y r) - z' (y r)) → z.comp y = z'.comp y ∧ g.map z = g.map z')
theorem aux_sym_5862 (w : auxDef_6781) (aux_sym_10091 : aux_sym_8415) (aux_sym_4847 : mvpolyDetRingHomDef) (aux_sym_5086 : aux_sym_7947) (aux_sym_6886 : ringHomCoprimeDef_3) (aux_sym_4243 : ringHomDef_107) (aux_sym_8248 : AuxNs915) (sp : auxDef_13919) : aux_sym_6501 :=
  aux_lem_24481 aux_sym_6886 <| aux_lem_24481 aux_sym_4243 <| aux_lem_24481 aux_sym_8248 <| aux_lem_24481 sp <|
    aux_decl_580 fun D _ p _ e _ h3 _ sp _ aux_sym_8248 _ aux_sym_4243 _ aux_sym_6886 N k M aux_sym_3979 a m U φ I _ _ n b κ V π y g s z hz z' e1 => by
  obtain ⟨T, ρ, ρ', h1, h2, h4, x⟩ := aux_sym_10405 (aux_sym_8840 w _) aux_sym_10091 aux_sym_4847 s.2.2.1 s.2.2.1
  have aux_sym_9569 := (aux_sym_8840 w e.toLoc).2.1
  obtain ⟨v, rfl, rfl⟩ := x _ z z' aux_sym_9569.2 e1.symm
  obtain ⟨-, -, -, ⟨u, -⟩, s1⟩ := aux_lem_31184 w aux_sym_5086 aux_sym_4847 s h1
  obtain ⟨m', k', -, ⟨u', -⟩, s2⟩ := aux_lem_31184 w aux_sym_5086 aux_sym_4847 s h2
  have q := nonsing_inv_mul_cancel_right _ (g.map ρ') (aux_sym_1904 u)
  rw [h4, ← q, mul_assoc, mul_assoc, ← mul_assoc (g.map ρ)] at s2
  have P := ((aux_sym_6886 _ 0 b m' b m' _ _ _ _ _ _).2 (aux_sym_8248 M aux_sym_3979 a m b m' b m' N κ k' κ k' T _ _ _ _ _
    (u'.mul (isUnit_nonsing_inv_iff.2 u)) s1 s2)).1 _ v
  obtain ⟨aux_sym_1323, _, c, c', aux_sym_1492, aux_sym_4257⟩ := sp M aux_sym_3979 b m' e.W (v.comp T.j) aux_sym_9569 _ (aux_lem_15787 k' (aux_lem_17792 h3 k'))
  refine ⟨fun i f cf l => ?_, fun d => ?_⟩
  · have o : ∀ z ∈ V.aux_sym_4509, z (y (f i)) = 1 := fun z hz => by
      obtain ⟨α, _, -, -, -, _, _, -, o, -⟩ := (aux_sym_4243 M aux_sym_3979 a m b m' N κ V _ _ _ s.2.2.2.2).2.2.2.2.1 _ (aux_eq_lem_11743 hz)
      exact aux_injective_lem_273 e.toLoc ((Subtype.ext (((cf _ _ _ o).2 i).trans (div_self (cf _ _ _ o).1.2.1))).trans (map_one _).symm)
    exact ((congrArg (_ * ·) (o _ ((h2.aux_sym_4775 v).trans ((h1.aux_sym_4775 v).symm.trans hz)))).trans (mul_one _)).symm.trans
      ((aux_sym_1323 b m' _ _ _ i f i f P cf cf l i).trans ((congrArg (· * _) (o _ hz)).trans (one_mul _)))
  · obtain ⟨r1, r2, -⟩ := aux_sym_4257 _ _ _ P (aux_lem_11361 aux_sym_9569.2 isUnit_one (aux_decl_401 aux_sym_1492 d)) inferInstance
    refine ⟨r1, Eq.trans ?_ (congrArg (Matrix.map · v) q)⟩
    beta_reduce
    rw [Matrix.map_mul, r2, one_mul]
    rfl

def aux_sym_1559 : Prop := primeDef_117 fun {_ _ p _} e _ => ∀ N, ringHomDef_123 e (4 * N + 1) fun {_ _ U _} I => U.aux_sym_9049 → ∀ n ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N,
  ∀ b κ V π y g, AuxStruct242 N b κ I n V π y g → Nontrivial V.S → (∀ r, ∃ v, (p : V.S) ∣ y r - π v) → ∃ y g, AuxStruct242 N b κ I n U (.id _) y g
theorem aux_sym_9054 (w : auxDef_6781) (aux_sym_4847 : mvpolyDetRingHomDef) (aux_sym_5086 : aux_sym_7947) (aux_sym_4711 : auxDef_2625) (aux_sym_5923 : auxDef_721) (ar : ringHomDef_25) (aux_sym_3549 : ringHomDef_31) (hf : aux_decl_312) (aux_sym_9569 : aux_sym_1448) (aux_sym_5862 : aux_sym_6501) : aux_sym_1559 :=
  aux_lem_24481 (toE aux_sym_5923) <| aux_lem_24481 (toE ar) <| aux_lem_24481 aux_sym_3549 <| aux_lem_24481 hf <| aux_lem_24481 aux_sym_9569 <| aux_lem_24481 aux_sym_5862 <| aux_lem_24481 (toE (toP aux_sym_6671.aux_sym_6522.aux_sym_304)) <| aux_lem_24481 (toE (toP aux_decl_292)) <|
    aux_decl_580 fun D _ p _ e _ _ _ ln _ fb _ aux_sym_5862 _ aux_sym_9569 _ hf _ aux_sym_3549 _ ar _ ⟨r⟩ N M aux_sym_3979 a m U φ I l nb d n hn b κ V π y g s aux_sym_4826 h => by
  have W := aux_sym_8840 w e.toLoc
  have hm := s.2.2.1
  have st := (((aux_sym_5086 p _ _ U W).2 V π hm).2.2.1 d aux_sym_4826).1
  have inj := injective_of_ring_hom_lem_12 st U.pad V.pad.1
  have key : ∀ u ∈ Set.range y ∪ {u | ∃ i j, u = g i j}, u ∈ π.range := fun u hu => (aux_sym_4711 p _ _ U W V π u hm d aux_sym_4826).2 (fun z hz z' e1 => by
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ := (aux_sym_5862 N _ M aux_sym_3979 a m U φ I l nb n b κ V π y g s z hz z' e1).2 fun r => (h r).elim fun v c => by
      have := dvd_sub (of_ring_hom_lem_150 z c) (of_ring_hom_lem_150 z' c)
      rwa [map_sub, map_sub, show z (π v) = z' (π v) from DFunLike.congr_fun e1 v, sub_sub_sub_cancel_right] at this
    rcases hu with ⟨r, rfl⟩ | ⟨i, j, rfl⟩
    exacts [DFunLike.congr_fun aux_sym_1323 r, congrFun₂ aux_sym_1492 i j]) fun z hz => by
      obtain ⟨f, F, f1, rfl, aux_sym_2616⟩ := ar r _ U V π hm d aux_sym_4826 z hz
      refine aux_sym_1023 hu (aux_sym_9569 r N M aux_sym_3979 a m U φ I l nb n hn b κ V π y g s f F f1 aux_sym_2616 (aux_sym_4897.2 fun c => (h c).elim fun v t => ⟨f v, ?_⟩))
      have := of_ring_hom_lem_150 F t
      rwa [map_sub, show F (π v) = r.ι (f v) from DFunLike.congr_fun aux_sym_2616 v] at this
  obtain ⟨y, rfl⟩ := aux_lem_2414 π inj y fun r => key _ (.inl ⟨r, rfl⟩)
  choose g₀ hg using fun i j => key _ (.inr ⟨i, j, rfl⟩)
  obtain rfl : (of g₀).map π = g := Matrix.ext hg
  obtain ⟨m', k', -, aux_sym_1524, F⟩ := s
  rw [← aux_sym_9867 hm, ← Matrix.map_mul, ← Matrix.map_mul] at F
  obtain ⟨-, δ, hδ, -⟩ := aux_sym_4847 p _ _ V W
  obtain ⟨⟨⟨u, -⟩, -⟩, aux_sym_4725, -, G, g1, g2⟩ := I.fr
  obtain ⟨⟨⟨-, aux_sym_4565⟩, -⟩, -, t, t1, -, t2⟩ := I.ok
  refine ⟨y, of g₀, m', k', aux_sym_10576.aux_decl_6, aux_lem_11536 (ln _ U.pad).1 inj aux_sym_1524, ⟨nb, fun ψ l' => hf _ a m U.S _ I.x G ψ U.pad aux_sym_4565 l' ⟨φ, l, g1⟩
    (aux_lem_23276 (aux_sym_8164 _) U.pad.1 ((fb _ _ _ ((aux_sym_3549 _ a m).2 _ l).1 U.S _ I.x U.pad aux_sym_4565).2 G g1).1
      (aux_lem_16016 u aux_sym_4725 (t2 ▸ aux_sym_3805 (aux_lem_29681 _) (aux_sym_8275 t1.2)) g2))⟩, aux_lem_8224 hm st F.aux_sym_9054, fun φ φ' d => ?_⟩
  obtain ⟨d', hd⟩ := aux_eq_lem_11666 W aux_sym_4847 π V.pad.2.toIsHausdorff δ (fun i l => (hm.2 l).symm ▸ (hδ i).2 l) d
  exact aux_lem_6258 inj hd (F.fl φ φ' d')

theorem aux_sym_8711 (w : auxDef_6781) (aux_sym_1486 : powerSeriesIdealRingHomDef) (el : aux_sym_8539) (ex : aux_sym_9697) (aux_sym_10091 : aux_sym_8415) (e1 : auxDef_12116) (aux_sym_4847 : mvpolyDetRingHomDef) (aux_sym_5086 : aux_sym_7947) (aux_sym_4711 : auxDef_2625) (aux_sym_5923 : auxDef_721) (ar : ringHomDef_25)
    (aux_sym_3549 : ringHomDef_31) (cn : ringHomDef_172) (aux_sym_10007 : aux_sym_8992) (ch : auxDef_7244) (aux_sym_9569 : aux_sym_1448) (aux_sym_5862 : aux_sym_6501) (aux_sym_9054 : aux_sym_1559) : auxDef_9754 :=
  aux_lem_24481 (toE aux_sym_5923) <| aux_lem_24481 (toE ar) <| aux_lem_24481 aux_sym_3549 <| aux_lem_24481 (toE (toP cn)) <| aux_lem_24481 aux_sym_10007 <| aux_lem_24481 ch <| aux_lem_24481 aux_sym_9569 <| aux_lem_24481 aux_sym_5862 <| aux_lem_24481 aux_sym_9054 <|
    aux_decl_580 fun D _ p _ e _ _ _ aux_sym_9054 _ aux_sym_5862 _ aux_sym_9569 _ ch _ aux_sym_10007 _ cn _ aux_sym_3549 _ ar _ ⟨r⟩ N M aux_sym_3979 a m U φ I l nb n hn P hP aux_sym_5409 => by
  have W := aux_sym_8840 w e.toLoc
  obtain ⟨-, pa, -, h_step_45741, -, ac, -⟩ := w.2 p e.toLoc
  have cn := fun U I => ((cn _ _ _ ((aux_sym_3549 _ a m).2 _ l).1 e.W rfl e.ringHomDef_149 U W h_step_45741).2 (4 * N + 1) I).1
  have := aux_sym_7689.aux_sym_94 r
  have := W.2.2.1.isPrime
  obtain ⟨𝔪, h_step_53203, le⟩ := P.exists_le_maximal hP.ne_top
  obtain ⟨z, hz, rfl⟩ := (e1 p _ _ U W).2.2.1 𝔪 h_step_53203
  obtain ⟨U₁, τ₁, z, a1, d1, rfl⟩ := aux_sym_158 W e1 pa.2 this z
  replace hz : z ∈ U₁.aux_sym_4509 := (a1.aux_sym_4775 z).symm.trans hz
  obtain ⟨I₁, P₁⟩ := cn U I U₁ τ₁ a1
  have h_step_34526 : aux_sym_2733 a U₁ I₁.x := P₁.2.1 ▸ nb.pull a1
  obtain ⟨a', κ, V₀, π₀, x', g', s₀, d₀⟩ := aux_sym_10007 N M aux_sym_3979 a m U₁ φ I₁ l h_step_34526 d1 n hn
  obtain ⟨f, F₀, f1, rfl, aux_sym_2616⟩ := ar r _ U₁ V₀ π₀ s₀.2.2.1 d1 ⟨1, 0, fun t => d₀.one_notMem (t ▸ zero_mem _)⟩ z hz
  obtain ⟨V, F, b, π', y, g, h', s, rfl, aux_sym_6129⟩ := ch N _ M aux_sym_3979 a m U₁ φ I₁ l h_step_34526 n a' κ V₀ π₀ x' g' s₀ r.O _ r.ρ F₀ r.aux_sym_3807.1 r.res.1
    (r.aux_sym_3807.2.2.1.eq_of_le (RingHom.ker_ne_top _) ((Ideal.span_singleton_le_iff_mem _).2 r.res.2.1)).symm
    (aux_sym_4897.2 fun c => ⟨_, 0, (sub_eq_zero.2 (DFunLike.congr_fun aux_sym_2616 _)).trans (mul_zero _).symm⟩)
  obtain ⟨i, c, cf, -⟩ := e.fld_1150.fn _ b s.1
  obtain ⟨h, h1, h2⟩ := e.fld_1150.eta _ b s.1 i c cf
  obtain ⟨h', h4⟩ := Ideal.Quotient.mk_surjective h⁻¹.1
  obtain ⟨U₂, V₂, τ, ρ, ω, f', aux_sym_8407, aux_sym_6691, aux_sym_5404, d2, aux_sym_6544, aux_sym_9087, rfl, aux_sym_7089⟩ := aux_sym_5928 W el ex aux_sym_10091 e1 aux_sym_4847 aux_sym_5086 s.2.2.1 d1 y (fun o : Option _ => o.elim h' c) h2
    (Subring.closure_mono (Set.insert_subset ⟨none, h4⟩ fun _ ⟨j, t⟩ => ⟨some j, t⟩)) r.aux_sym_3807.2.2.2 (aux_sym_1486 p 1 _ _ W.1 pa h_step_45741).2.2.1.2 r.aux_sym_3807.1.2
    (aux_sym_1704 r.aux_sym_3807.2.2.2 r.aux_sym_3807.2.2.1.isPrime) (F := F) aux_sym_2616 (aux_sym_4897.1 aux_sym_6129) fun o => ((aux_sym_4711 p _ _ U₁ W V _ _ s.2.2.1 d1 F.domain_nontrivial).1
      (fun z hz z' e1 => by
        have E := (aux_sym_5862 N _ M aux_sym_3979 a m U₁ φ I₁ l h_step_34526 n b κ V _ y g s z hz z' e1).1 i c cf
        refine aux_lem_29374.1 (o.rec ?_ fun j => congrArg _ (E j))
        show aux_sym_7848 (z.comp y) (mk _ h') = aux_sym_7848 (z'.comp y) (mk _ h')
        rw [h4]
        exact congrArg (·⁻¹.1) (Units.ext (RingHom.eqOn_set_closure (f := aux_sym_7848 (z.comp y)) (g := aux_sym_7848 (z'.comp y))
          (by rintro _ ⟨j, rfl⟩; exact congrArg (mk _) (E j)) h1) : Units.map (aux_sym_7848 _).toMonoidHom h = Units.map (aux_sym_7848 _).toMonoidHom h))
      _ hz (aux_sym_1023 (.inl ⟨_, rfl⟩) (aux_sym_9569 r N M aux_sym_3979 a m U₁ φ I₁ l h_step_34526 n hn b κ V _ y g s f F f1 aux_sym_2616 aux_sym_6129))).imp fun _ =>
        .imp fun _ => .imp_left MvPowerSeries.isUnit_iff_constantCoeff.2
  obtain ⟨I₂, P₂⟩ := cn U₁ I₁ U₂ τ aux_sym_8407
  obtain ⟨y₀, g₀, s₂⟩ := aux_sym_9054 N M aux_sym_3979 a m U₂ φ I₂ l (P₂.2.1 ▸ h_step_34526.pull aux_sym_8407) d2 n hn b κ V₂ ω _ _
    ((aux_iff_lem_1536 P₂ aux_sym_5404).1 (aux_sym_9087 ▸ aux_lem_31184 w aux_sym_5086 aux_sym_4847 s aux_sym_6691)) aux_sym_6544 aux_sym_7089
  obtain ⟨Q, -, q⟩ := ((aux_sym_5086 p _ _ U W).2 U₂ _ (a1.comp aux_sym_8407)).2.2.2 P ((aux_sym_6695 p e.W).comap (constantCoeff.comp f')) hP inferInstance aux_sym_5409 le
  exact ⟨b, κ, U₂, _, _, _, (aux_iff_lem_1536 P₁ aux_sym_8407).2 ((aux_iff_lem_1536 P₂ aux_sym_10576.aux_decl_6).2 s₂), Q, q⟩
theorem aux_decl_305 (w : auxDef_6781) (aux_sym_1486 : powerSeriesIdealRingHomDef) (aux_sym_9957 : auxDef_8135) (el : aux_sym_8539) (ex : aux_sym_9697) (aux_sym_10091 : aux_sym_8415) (e1 : auxDef_12116) (aux_sym_4847 : mvpolyDetRingHomDef) (aux_sym_5086 : aux_sym_7947) (aux_sym_4711 : auxDef_2625) (aux_sym_5923 : auxDef_721)
    (ar : ringHomDef_25) (aux_sym_3549 : ringHomDef_31) (aux_sym_6886 : ringHomCoprimeDef_3) (hf : aux_decl_312) (cn : ringHomDef_172) (ld : auxDef_12837) (hc : ringHomDef_139) (aux_sym_4243 : ringHomDef_107) (aux_sym_10007 : aux_sym_8992) (aux_sym_8248 : AuxNs915) (sp : auxDef_13919)
    (ch : auxDef_7244) : auxDef_9754 :=
  have a := aux_sym_9569 w aux_sym_9957 aux_sym_3549 aux_sym_6886 cn aux_sym_4243 hc ld
  have b := aux_sym_5862 w aux_sym_10091 aux_sym_4847 aux_sym_5086 aux_sym_6886 aux_sym_4243 aux_sym_8248 sp
  aux_sym_8711 w aux_sym_1486 el ex aux_sym_10091 e1 aux_sym_4847 aux_sym_5086 aux_sym_4711 aux_sym_5923 ar aux_sym_3549 cn aux_sym_10007 ch a b (aux_sym_9054 w aux_sym_4847 aux_sym_5086 aux_sym_4711 aux_sym_5923 ar aux_sym_3549 hf a b)

end aux_sym_6671.aux_sym_6390.AuxNs6655
