import LaterLaneRange000
import LaterLaneRange012
import LaterLaneRange024
import LaterLaneRange036
import LaterLaneRange048
import LaterLaneRange060
import LaterLaneRange072
import LaterLaneRange084
import LaterLaneRange096
import LaterLaneRange108
import LaterLaneRange120
import LaterLaneRange132
import LaterLaneRange144
import LaterLaneRange156
import LaterLaneRange168
import LaterLaneRange180
import LaterLaneRange192
import LaterLaneRange204
import LaterLaneRange216
import LaterLaneRange228
import LaterLaneRange240
import LaterLaneRange252
import LaterLaneRange264
import LaterLaneRange276
import LaterLaneRange288
import LaterLaneRange300
import LaterLaneRange312
import LaterLaneRange324
import LaterLaneRange336
import LaterLaneRange348
import LaterLaneRange360
import LaterLaneRange372
import LaterLaneRange384
import LaterLaneRange396
import LaterLaneRange408
import LaterLaneRange420
import LaterLaneRange432
import LaterLaneRange444
import LaterLaneRange456
import LaterLaneRange468
import LaterLaneRange480
import LaterLaneRange492
import LaterLaneRange504
import LaterLaneRange516
import LaterLaneRange528
import LaterLaneRange540
import LaterLaneRange552
import LaterLaneRange564
import LaterLaneRange576
import LaterLaneRange588
import LaterLaneRange600
import LaterLaneRange612
import LaterLaneRange624
import LaterLaneRange636
import LaterLaneRange648
import LaterLaneRange660
import LaterLaneRange672
import LaterLaneRange684
import LaterLaneRange696
import LaterLaneRange708
import LaterLaneRange720
import LaterLaneRange732
import LaterLaneRange744
import LaterLaneRange756
import LaterLaneRange768
import LaterLaneRange780
import LaterLaneRange792
import LaterLaneRange804
import LaterLaneRange816
import LaterLaneRange828
import LaterLaneRange840
import LaterLaneRange852
import LaterLaneRange864
import LaterLaneRange876
import LaterLaneRange888
import LaterLaneRange900
import LaterLaneRange912

namespace PfoertnerChecks

private theorem joinedLanes0to24 : scanLaneRange 0 24 = true :=
  join_lane_ranges (offset := 0) (a := 12) (b := 12) laneRange0 laneRange12

private theorem joinedLanes24to48 : scanLaneRange 24 24 = true :=
  join_lane_ranges (offset := 24) (a := 12) (b := 12) laneRange24 laneRange36

private theorem joinedLanes0to48 : scanLaneRange 0 48 = true :=
  join_lane_ranges (offset := 0) (a := 24) (b := 24) joinedLanes0to24 joinedLanes24to48

private theorem joinedLanes48to72 : scanLaneRange 48 24 = true :=
  join_lane_ranges (offset := 48) (a := 12) (b := 12) laneRange48 laneRange60

private theorem joinedLanes84to108 : scanLaneRange 84 24 = true :=
  join_lane_ranges (offset := 84) (a := 12) (b := 12) laneRange84 laneRange96

private theorem joinedLanes72to108 : scanLaneRange 72 36 = true :=
  join_lane_ranges (offset := 72) (a := 12) (b := 24) laneRange72 joinedLanes84to108

private theorem joinedLanes48to108 : scanLaneRange 48 60 = true :=
  join_lane_ranges (offset := 48) (a := 24) (b := 36) joinedLanes48to72 joinedLanes72to108

private theorem joinedLanes0to108 : scanLaneRange 0 108 = true :=
  join_lane_ranges (offset := 0) (a := 48) (b := 60) joinedLanes0to48 joinedLanes48to108

private theorem joinedLanes108to132 : scanLaneRange 108 24 = true :=
  join_lane_ranges (offset := 108) (a := 12) (b := 12) laneRange108 laneRange120

private theorem joinedLanes144to168 : scanLaneRange 144 24 = true :=
  join_lane_ranges (offset := 144) (a := 12) (b := 12) laneRange144 laneRange156

private theorem joinedLanes132to168 : scanLaneRange 132 36 = true :=
  join_lane_ranges (offset := 132) (a := 12) (b := 24) laneRange132 joinedLanes144to168

private theorem joinedLanes108to168 : scanLaneRange 108 60 = true :=
  join_lane_ranges (offset := 108) (a := 24) (b := 36) joinedLanes108to132 joinedLanes132to168

private theorem joinedLanes168to192 : scanLaneRange 168 24 = true :=
  join_lane_ranges (offset := 168) (a := 12) (b := 12) laneRange168 laneRange180

private theorem joinedLanes204to228 : scanLaneRange 204 24 = true :=
  join_lane_ranges (offset := 204) (a := 12) (b := 12) laneRange204 laneRange216

private theorem joinedLanes192to228 : scanLaneRange 192 36 = true :=
  join_lane_ranges (offset := 192) (a := 12) (b := 24) laneRange192 joinedLanes204to228

private theorem joinedLanes168to228 : scanLaneRange 168 60 = true :=
  join_lane_ranges (offset := 168) (a := 24) (b := 36) joinedLanes168to192 joinedLanes192to228

private theorem joinedLanes108to228 : scanLaneRange 108 120 = true :=
  join_lane_ranges (offset := 108) (a := 60) (b := 60) joinedLanes108to168 joinedLanes168to228

private theorem joinedLanes0to228 : scanLaneRange 0 228 = true :=
  join_lane_ranges (offset := 0) (a := 108) (b := 120) joinedLanes0to108 joinedLanes108to228

private theorem joinedLanes228to252 : scanLaneRange 228 24 = true :=
  join_lane_ranges (offset := 228) (a := 12) (b := 12) laneRange228 laneRange240

private theorem joinedLanes252to276 : scanLaneRange 252 24 = true :=
  join_lane_ranges (offset := 252) (a := 12) (b := 12) laneRange252 laneRange264

private theorem joinedLanes228to276 : scanLaneRange 228 48 = true :=
  join_lane_ranges (offset := 228) (a := 24) (b := 24) joinedLanes228to252 joinedLanes252to276

private theorem joinedLanes276to300 : scanLaneRange 276 24 = true :=
  join_lane_ranges (offset := 276) (a := 12) (b := 12) laneRange276 laneRange288

private theorem joinedLanes312to336 : scanLaneRange 312 24 = true :=
  join_lane_ranges (offset := 312) (a := 12) (b := 12) laneRange312 laneRange324

private theorem joinedLanes300to336 : scanLaneRange 300 36 = true :=
  join_lane_ranges (offset := 300) (a := 12) (b := 24) laneRange300 joinedLanes312to336

private theorem joinedLanes276to336 : scanLaneRange 276 60 = true :=
  join_lane_ranges (offset := 276) (a := 24) (b := 36) joinedLanes276to300 joinedLanes300to336

private theorem joinedLanes228to336 : scanLaneRange 228 108 = true :=
  join_lane_ranges (offset := 228) (a := 48) (b := 60) joinedLanes228to276 joinedLanes276to336

private theorem joinedLanes336to360 : scanLaneRange 336 24 = true :=
  join_lane_ranges (offset := 336) (a := 12) (b := 12) laneRange336 laneRange348

private theorem joinedLanes372to396 : scanLaneRange 372 24 = true :=
  join_lane_ranges (offset := 372) (a := 12) (b := 12) laneRange372 laneRange384

private theorem joinedLanes360to396 : scanLaneRange 360 36 = true :=
  join_lane_ranges (offset := 360) (a := 12) (b := 24) laneRange360 joinedLanes372to396

private theorem joinedLanes336to396 : scanLaneRange 336 60 = true :=
  join_lane_ranges (offset := 336) (a := 24) (b := 36) joinedLanes336to360 joinedLanes360to396

private theorem joinedLanes396to420 : scanLaneRange 396 24 = true :=
  join_lane_ranges (offset := 396) (a := 12) (b := 12) laneRange396 laneRange408

private theorem joinedLanes432to456 : scanLaneRange 432 24 = true :=
  join_lane_ranges (offset := 432) (a := 12) (b := 12) laneRange432 laneRange444

private theorem joinedLanes420to456 : scanLaneRange 420 36 = true :=
  join_lane_ranges (offset := 420) (a := 12) (b := 24) laneRange420 joinedLanes432to456

private theorem joinedLanes396to456 : scanLaneRange 396 60 = true :=
  join_lane_ranges (offset := 396) (a := 24) (b := 36) joinedLanes396to420 joinedLanes420to456

private theorem joinedLanes336to456 : scanLaneRange 336 120 = true :=
  join_lane_ranges (offset := 336) (a := 60) (b := 60) joinedLanes336to396 joinedLanes396to456

private theorem joinedLanes228to456 : scanLaneRange 228 228 = true :=
  join_lane_ranges (offset := 228) (a := 108) (b := 120) joinedLanes228to336 joinedLanes336to456

private theorem joinedLanes0to456 : scanLaneRange 0 456 = true :=
  join_lane_ranges (offset := 0) (a := 228) (b := 228) joinedLanes0to228 joinedLanes228to456

private theorem joinedLanes456to480 : scanLaneRange 456 24 = true :=
  join_lane_ranges (offset := 456) (a := 12) (b := 12) laneRange456 laneRange468

private theorem joinedLanes480to504 : scanLaneRange 480 24 = true :=
  join_lane_ranges (offset := 480) (a := 12) (b := 12) laneRange480 laneRange492

private theorem joinedLanes456to504 : scanLaneRange 456 48 = true :=
  join_lane_ranges (offset := 456) (a := 24) (b := 24) joinedLanes456to480 joinedLanes480to504

private theorem joinedLanes504to528 : scanLaneRange 504 24 = true :=
  join_lane_ranges (offset := 504) (a := 12) (b := 12) laneRange504 laneRange516

private theorem joinedLanes540to564 : scanLaneRange 540 24 = true :=
  join_lane_ranges (offset := 540) (a := 12) (b := 12) laneRange540 laneRange552

private theorem joinedLanes528to564 : scanLaneRange 528 36 = true :=
  join_lane_ranges (offset := 528) (a := 12) (b := 24) laneRange528 joinedLanes540to564

private theorem joinedLanes504to564 : scanLaneRange 504 60 = true :=
  join_lane_ranges (offset := 504) (a := 24) (b := 36) joinedLanes504to528 joinedLanes528to564

private theorem joinedLanes456to564 : scanLaneRange 456 108 = true :=
  join_lane_ranges (offset := 456) (a := 48) (b := 60) joinedLanes456to504 joinedLanes504to564

private theorem joinedLanes564to588 : scanLaneRange 564 24 = true :=
  join_lane_ranges (offset := 564) (a := 12) (b := 12) laneRange564 laneRange576

private theorem joinedLanes600to624 : scanLaneRange 600 24 = true :=
  join_lane_ranges (offset := 600) (a := 12) (b := 12) laneRange600 laneRange612

private theorem joinedLanes588to624 : scanLaneRange 588 36 = true :=
  join_lane_ranges (offset := 588) (a := 12) (b := 24) laneRange588 joinedLanes600to624

private theorem joinedLanes564to624 : scanLaneRange 564 60 = true :=
  join_lane_ranges (offset := 564) (a := 24) (b := 36) joinedLanes564to588 joinedLanes588to624

private theorem joinedLanes624to648 : scanLaneRange 624 24 = true :=
  join_lane_ranges (offset := 624) (a := 12) (b := 12) laneRange624 laneRange636

private theorem joinedLanes660to684 : scanLaneRange 660 24 = true :=
  join_lane_ranges (offset := 660) (a := 12) (b := 12) laneRange660 laneRange672

private theorem joinedLanes648to684 : scanLaneRange 648 36 = true :=
  join_lane_ranges (offset := 648) (a := 12) (b := 24) laneRange648 joinedLanes660to684

private theorem joinedLanes624to684 : scanLaneRange 624 60 = true :=
  join_lane_ranges (offset := 624) (a := 24) (b := 36) joinedLanes624to648 joinedLanes648to684

private theorem joinedLanes564to684 : scanLaneRange 564 120 = true :=
  join_lane_ranges (offset := 564) (a := 60) (b := 60) joinedLanes564to624 joinedLanes624to684

private theorem joinedLanes456to684 : scanLaneRange 456 228 = true :=
  join_lane_ranges (offset := 456) (a := 108) (b := 120) joinedLanes456to564 joinedLanes564to684

private theorem joinedLanes684to708 : scanLaneRange 684 24 = true :=
  join_lane_ranges (offset := 684) (a := 12) (b := 12) laneRange684 laneRange696

private theorem joinedLanes720to744 : scanLaneRange 720 24 = true :=
  join_lane_ranges (offset := 720) (a := 12) (b := 12) laneRange720 laneRange732

private theorem joinedLanes708to744 : scanLaneRange 708 36 = true :=
  join_lane_ranges (offset := 708) (a := 12) (b := 24) laneRange708 joinedLanes720to744

private theorem joinedLanes684to744 : scanLaneRange 684 60 = true :=
  join_lane_ranges (offset := 684) (a := 24) (b := 36) joinedLanes684to708 joinedLanes708to744

private theorem joinedLanes744to768 : scanLaneRange 744 24 = true :=
  join_lane_ranges (offset := 744) (a := 12) (b := 12) laneRange744 laneRange756

private theorem joinedLanes780to804 : scanLaneRange 780 24 = true :=
  join_lane_ranges (offset := 780) (a := 12) (b := 12) laneRange780 laneRange792

private theorem joinedLanes768to804 : scanLaneRange 768 36 = true :=
  join_lane_ranges (offset := 768) (a := 12) (b := 24) laneRange768 joinedLanes780to804

private theorem joinedLanes744to804 : scanLaneRange 744 60 = true :=
  join_lane_ranges (offset := 744) (a := 24) (b := 36) joinedLanes744to768 joinedLanes768to804

private theorem joinedLanes684to804 : scanLaneRange 684 120 = true :=
  join_lane_ranges (offset := 684) (a := 60) (b := 60) joinedLanes684to744 joinedLanes744to804

private theorem joinedLanes804to828 : scanLaneRange 804 24 = true :=
  join_lane_ranges (offset := 804) (a := 12) (b := 12) laneRange804 laneRange816

private theorem joinedLanes840to864 : scanLaneRange 840 24 = true :=
  join_lane_ranges (offset := 840) (a := 12) (b := 12) laneRange840 laneRange852

private theorem joinedLanes828to864 : scanLaneRange 828 36 = true :=
  join_lane_ranges (offset := 828) (a := 12) (b := 24) laneRange828 joinedLanes840to864

private theorem joinedLanes804to864 : scanLaneRange 804 60 = true :=
  join_lane_ranges (offset := 804) (a := 24) (b := 36) joinedLanes804to828 joinedLanes828to864

private theorem joinedLanes864to888 : scanLaneRange 864 24 = true :=
  join_lane_ranges (offset := 864) (a := 12) (b := 12) laneRange864 laneRange876

private theorem joinedLanes900to924 : scanLaneRange 900 24 = true :=
  join_lane_ranges (offset := 900) (a := 12) (b := 12) laneRange900 laneRange912

private theorem joinedLanes888to924 : scanLaneRange 888 36 = true :=
  join_lane_ranges (offset := 888) (a := 12) (b := 24) laneRange888 joinedLanes900to924

private theorem joinedLanes864to924 : scanLaneRange 864 60 = true :=
  join_lane_ranges (offset := 864) (a := 24) (b := 36) joinedLanes864to888 joinedLanes888to924

private theorem joinedLanes804to924 : scanLaneRange 804 120 = true :=
  join_lane_ranges (offset := 804) (a := 60) (b := 60) joinedLanes804to864 joinedLanes864to924

private theorem joinedLanes684to924 : scanLaneRange 684 240 = true :=
  join_lane_ranges (offset := 684) (a := 120) (b := 120) joinedLanes684to804 joinedLanes804to924

private theorem joinedLanes456to924 : scanLaneRange 456 468 = true :=
  join_lane_ranges (offset := 456) (a := 228) (b := 240) joinedLanes456to684 joinedLanes684to924

private theorem joinedLanes0to924 : scanLaneRange 0 924 = true :=
  join_lane_ranges (offset := 0) (a := 456) (b := 468) joinedLanes0to456 joinedLanes456to924

theorem allLaterLanes (r : Nat) (hr : r < 924) (primitive : primitiveLane r = true) :
    scanLaterLane r = true :=
  checked_lane_of_range joinedLanes0to924 (Nat.zero_le r) hr primitive

end PfoertnerChecks
