module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_12027 (h_step_20385 : weierstrassPolyDef_2) (hSub : polyAevalDef_22)
    (h_step_17875 : weierstrassPolyAlgHomDef) (h_step_30335 : weierstrassAlgHomZmodDef_7) (h_step_48755 : auxDef_3642) : weierstrassAlgHomZmodDef_11 :=
  h_step_48755 h_step_20385 hSub h_step_17875 h_step_30335

theorem aux_lem_15892 (h_step_20385 : weierstrassPolyDef_2) (hSub : polyAevalDef_22)
    (h_step_17875 : weierstrassPolyAlgHomDef) (h_step_30335 : weierstrassAlgHomZmodDef_7) (h_step_48755 : auxDef_3642) (h_step_54407 : weierstrassAlgHomZmodDef_10)
    (h_step_22239 : auxDef_6234) : weierstrassPrimeDef_13 :=
  h_step_22239 (aux_lem_12027 h_step_20385 hSub h_step_17875 h_step_30335 h_step_48755) h_step_54407

theorem aux_lem_22621 (h_step_22239 : weierstrassPrimeDef_13) (h_step_26759 : auxDef_13099) :
    AuxNs4869 :=
  h_step_26759 h_step_22239

theorem aux_lem_9611 (h_step_3556 : weierstrassPowerSeriesDef) (h_step_21980 : auxDef_1726) : weierstrassPowerSeriesPrimeDef :=
  h_step_21980 h_step_3556

theorem aux_lem_4470 (h_step_3556 : weierstrassPowerSeriesDef) (h_step_50371 : weierstrassPowerSeriesDef_3)
    (hAdd : weierstrassPowerSeriesDef_7) (h_step_10557 : weierstrassPowerSeriesAlgHomDef_2) (h_step_5812 : weierstrassPowerSeriesAlgHomDef)
    (h_step_20385 : weierstrassPolyDef_2) (hSub : polyAevalDef_22) (h_step_17875 : weierstrassPolyAlgHomDef)
    (h_step_30335 : weierstrassAlgHomZmodDef_7) (h_step_48755 : auxDef_3642) (h_step_54407 : weierstrassAlgHomZmodDef_10) (h_step_21980 : auxDef_1726)
    (hType : auxDef_8832) : weierstrassPowerSeriesDef_10 :=
  hType h_step_50371 hAdd h_step_10557 h_step_5812 (aux_lem_12027 h_step_20385 hSub h_step_17875 h_step_30335 h_step_48755) h_step_54407
    (aux_lem_9611 h_step_3556 h_step_21980)

theorem aux_lem_22705 (h_step_3556 : weierstrassPowerSeriesDef) (h_step_50371 : weierstrassPowerSeriesDef_3)
    (hAdd : weierstrassPowerSeriesDef_7) (h_step_4223 : weierstrassCoeffDef) (h_step_10557 : weierstrassPowerSeriesAlgHomDef_2)
    (h_step_5812 : weierstrassPowerSeriesAlgHomDef) (h_step_20385 : weierstrassPolyDef_2) (hSub : polyAevalDef_22)
    (h_step_17875 : weierstrassPolyAlgHomDef) (h_step_30335 : weierstrassAlgHomZmodDef_7) (h_step_48755 : auxDef_3642) (h_step_54407 : weierstrassAlgHomZmodDef_10)
    (h_step_21980 : auxDef_1726) (hType : auxDef_8832) (h_step_39216 : auxDef_10186) : weierstrassPowerSeriesDef_5 :=
  h_step_39216 h_step_3556 h_step_4223
    (aux_lem_4470 h_step_3556 h_step_50371 hAdd h_step_10557 h_step_5812 h_step_20385 hSub h_step_17875 h_step_30335 h_step_48755 h_step_54407 h_step_21980
      hType)

theorem aux_lem_3624 (h_step_3556 : weierstrassPowerSeriesDef) (h_step_50371 : weierstrassPowerSeriesDef_3)
    (hAdd : weierstrassPowerSeriesDef_7) (h_step_4223 : weierstrassCoeffDef) (h_step_10557 : weierstrassPowerSeriesAlgHomDef_2)
    (h_step_5812 : weierstrassPowerSeriesAlgHomDef) (h_step_20385 : weierstrassPolyDef_2) (hSub : polyAevalDef_22)
    (h_step_17875 : weierstrassPolyAlgHomDef) (h_step_30335 : weierstrassAlgHomZmodDef_7) (h_step_48755 : auxDef_3642) (h_step_54407 : weierstrassAlgHomZmodDef_10)
    (h_step_22239 : auxDef_6234) (h_step_21980 : auxDef_1726) (hType : auxDef_8832) (h_step_39216 : auxDef_10186)
    (h_step_56114 : weierstrassPowerSeriesDef_12) (h_step_39162 : weierstrassPowerSeriesComplexDef) (h_step_26759 : auxDef_13099)
    (h_step_54009 : auxDef_13758) : weierstrassComplexEventuallyDef_2 :=
  h_step_54009
    (aux_lem_22705 h_step_3556 h_step_50371 hAdd h_step_4223 h_step_10557 h_step_5812 h_step_20385 hSub h_step_17875 h_step_30335 h_step_48755 h_step_54407 h_step_21980
      hType h_step_39216)
    h_step_56114 h_step_39162 h_step_4223 h_step_3556
    (aux_lem_22621 (aux_lem_15892 h_step_20385 hSub h_step_17875 h_step_30335 h_step_48755 h_step_54407 h_step_22239) h_step_26759)

end AuxNs3019
